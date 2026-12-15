#include "flutter_window.h"

#include <desktop_multi_window/desktop_multi_window_plugin.h>
#include <texture_rgba_renderer/texture_rgba_renderer_plugin_c_api.h>
#include <flutter_gpu_texture_renderer/flutter_gpu_texture_renderer_plugin_c_api.h>

#include "flutter/generated_plugin_registrant.h"

#include <flutter/event_channel.h>
#include <flutter/event_sink.h>
#include <flutter/event_stream_handler_functions.h>
#include <flutter/method_channel.h>
#include <flutter/standard_method_codec.h>

#include <windows.h>
#include <commctrl.h>
#include <shellapi.h>
#include <shobjidl.h>
#include <propkey.h>
#include <propvarutil.h>
#include <cstdint>
#include <string>

#include <optional>
#include <memory>

#include "win32_desktop.h"

namespace {

// If the window is resized between the creation of the Flutter surface and the
// present of the first frame - which is what the PowerToys FancyZones option
// "Move newly created windows to their last known zone" does - the embedder's
// resize synchronization enters kResizeStarted and from then on only presents
// frames that match the new size. A frame already generated for the old size
// is rejected, nothing schedules a matching one, and the window stays white
// until a real resize re-enters OnWindowSizeChanged, which resets the resize
// target and resends the window metrics. That is why minimize/restore heals
// it; ForceChildRefresh() below does the same programmatically.
// https://github.com/rustdesk/rustdesk/issues/6756
// https://github.com/flutter/flutter/issues/159630
//
// The timer below drives that recovery. Two subtleties, verified against the
// embedder sources (identical in 3.24.5 and 3.44.0):
// - FlutterViewController::ForceRedraw() only schedules a frame when NO resize
//   is pending (resize_status_ == kDone), so it cannot heal the wedge above.
//   It is kept as a cheap first kick for the case it was designed for: a
//   window created hidden and shown later, with nothing scheduling a frame.
// - The SetNextFrameCallback used to detect the first frame fires when a frame
//   is GENERATED (raster thread), even if the resize gate then rejects its
//   present. So it must not be the only stop condition: one final
//   ForceChildRefresh() is issued to guarantee a present at the current size.
//   Note this premise is not load-bearing, and the redundancy is deliberate:
//   if the callback in fact only fired on a successful present, then
//   first_frame_rendered_ would stay false and the timer below would keep
//   nudging until it healed.
// This also relies on HandleTopLevelWindowProc not consuming WM_TIMER (no
// plugin registers a delegate for it today).
constexpr UINT_PTR kForceRedrawTimerId = 0xFB15;
constexpr UINT kForceRedrawIntervalMs = 200;
// Give up eventually (with a log), so a genuinely stuck engine doesn't keep a
// timer alive forever. 25 * 200ms covers slow starts comfortably.
constexpr UINT kForceRedrawMaxTries = 25;
// The first ticks use the cheap ForceRedraw(); later ticks use
// ForceChildRefresh(), which may block the platform thread for up to 2x100ms
// per call (each nudge re-enters the 100ms resize wait).
constexpr UINT kForceRedrawCheapTries = 2;

// A nonzero intermediate width can time out before Flutter resizes its surface.
// Restoring the old width then leaves that intermediate resize pending. Zero
// width resends metrics without creating a new resize target, as in the plugin.
void ForceChildRefresh(HWND child) {
  if (!child) {
    return;
  }
  // FancyZones can queue a hide before the Flutter view is reparented.
  if ((GetWindowLongPtr(child, GWL_STYLE) & WS_VISIBLE) == 0) {
    ShowWindow(child, SW_SHOWNA);
  }
  RECT rect;
  GetWindowRect(child, &rect);
  LONG width = rect.right - rect.left;
  LONG height = rect.bottom - rect.top;
  SetWindowPos(child, nullptr, 0, 0, 0, height,
               SWP_NOZORDER | SWP_NOOWNERZORDER | SWP_NOMOVE | SWP_FRAMECHANGED);
  SetWindowPos(child, nullptr, 0, 0, width, height,
               SWP_NOZORDER | SWP_NOOWNERZORDER | SWP_NOMOVE | SWP_FRAMECHANGED);
}


constexpr UINT_PTR kMirrorSubclassId = 0x4c424d52;
constexpr UINT kMirrorTrayMessage = WM_APP + 0x621;
constexpr UINT kMirrorTrayId = 0x4c42;

struct MirrorWindowState {
  bool dedicated = false;
  bool tray = false;
  bool manuallyOpened = false;
  int owner = 0;
  HICON smallIcon = nullptr;
  HICON largeIcon = nullptr;
};

NOTIFYICONDATAW MirrorTrayData(HWND hwnd) {
  NOTIFYICONDATAW data{};
  data.cbSize = sizeof(data);
  data.hWnd = hwnd;
  data.uID = kMirrorTrayId;
  data.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP;
  data.uCallbackMessage = kMirrorTrayMessage;
  data.hIcon = LoadIconW(nullptr, IDI_INFORMATION);
  lstrcpynW(data.szTip, L"RustDesk: remote session active. Click for permissions and disconnect.",
            static_cast<int>(sizeof(data.szTip) / sizeof(wchar_t)));
  return data;
}

void LeaveMirrorTray(HWND hwnd, MirrorWindowState* state, bool show) {
  if (!state->tray) return;
  auto data = MirrorTrayData(hwnd);
  Shell_NotifyIconW(NIM_DELETE, &data);
  state->tray = false;
  if (show) {
    ShowWindow(hwnd, SW_RESTORE);
    ShowWindow(hwnd, SW_SHOW);
    SetForegroundWindow(hwnd);
  }
}

LRESULT CALLBACK MirrorWindowProc(HWND hwnd, UINT message, WPARAM wparam,
                                 LPARAM lparam, UINT_PTR id, DWORD_PTR ref) {
  auto* state = reinterpret_cast<MirrorWindowState*>(ref);
  if (message == WM_SYSCOMMAND && state->dedicated &&
      (wparam & 0xfff0) == SC_MINIMIZE) return 0;
  if (message == kMirrorTrayMessage && state->tray &&
      (lparam == WM_LBUTTONUP || lparam == WM_RBUTTONUP || lparam == WM_LBUTTONDBLCLK)) {
    state->manuallyOpened = true;
    LeaveMirrorTray(hwnd, state, true);
    return 0;
  }
  static UINT taskbarCreated = RegisterWindowMessageW(L"TaskbarCreated");
  if (taskbarCreated && message == taskbarCreated && state->tray) {
    auto data = MirrorTrayData(hwnd);
    if (!Shell_NotifyIconW(NIM_ADD, &data)) {
      state->manuallyOpened = true;
      LeaveMirrorTray(hwnd, state, true);
    }
  }
  if (message == WM_NCDESTROY) {
    LeaveMirrorTray(hwnd, state, false);
    RemoveWindowSubclass(hwnd, MirrorWindowProc, id);
    if (state->smallIcon) DestroyIcon(state->smallIcon);
    if (state->largeIcon) DestroyIcon(state->largeIcon);
    delete state;
  }
  return DefSubclassProc(hwnd, message, wparam, lparam);
}

MirrorWindowState* GetMirrorWindowState(HWND hwnd, bool create) {
  DWORD_PTR ref = 0;
  if (GetWindowSubclass(hwnd, MirrorWindowProc, kMirrorSubclassId, &ref))
    return reinterpret_cast<MirrorWindowState*>(ref);
  if (!create) return nullptr;
  auto* state = new MirrorWindowState();
  if (!SetWindowSubclass(hwnd, MirrorWindowProc, kMirrorSubclassId,
                         reinterpret_cast<DWORD_PTR>(state))) {
    delete state;
    return nullptr;
  }
  return state;
}

void SetMirrorProgress(HWND hwnd, int status) {
  ITaskbarList3* taskbar = nullptr;
  if (SUCCEEDED(CoCreateInstance(CLSID_TaskbarList, nullptr, CLSCTX_INPROC_SERVER,
                                 IID_PPV_ARGS(&taskbar)))) {
    if (SUCCEEDED(taskbar->HrInit())) {
      TBPFLAG flag = status == 2 ? TBPF_NORMAL : status == 3 ? TBPF_ERROR :
                     status == 1 ? TBPF_PAUSED : TBPF_NOPROGRESS;
      taskbar->SetProgressState(hwnd, flag);
      if (status > 0) taskbar->SetProgressValue(hwnd, 1, 1);
    }
    taskbar->Release();
  }
}

void SetMirrorBrand(HWND hwnd, MirrorWindowState* state) {
  IPropertyStore* store = nullptr;
  if (SUCCEEDED(SHGetPropertyStoreForWindow(hwnd, IID_PPV_ARGS(&store)))) {
    PROPVARIANT value{};
    if (SUCCEEDED(InitPropVariantFromString(L"LaBella.SurfaceMirror.Current", &value))) {
      store->SetValue(PKEY_AppUserModel_ID, value);
      PropVariantClear(&value);
    }
    store->Commit();
    store->Release();
  }
  wchar_t local[32768]{};
  DWORD n = GetEnvironmentVariableW(L"LOCALAPPDATA", local, 32768);
  std::wstring path;
  if (n > 0 && n < 32768)
    path = std::wstring(local) + L"\\LaBella\\SurfaceMirror\\LaBella_Surface_Mirror.ico";
  if (path.empty() || GetFileAttributesW(path.c_str()) == INVALID_FILE_ATTRIBUTES) {
    wchar_t executable[32768]{};
    DWORD len = GetModuleFileNameW(nullptr, executable, 32768);
    if (!len || len >= 32768) return;
    path.assign(executable, len);
    auto slash = path.find_last_of(L"\\/");
    if (slash == std::wstring::npos) return;
    path = path.substr(0, slash + 1) + L"LaBella_Surface_Mirror.ico";
  }
  if (!state->smallIcon)
    state->smallIcon = reinterpret_cast<HICON>(LoadImageW(nullptr, path.c_str(), IMAGE_ICON, 16, 16, LR_LOADFROMFILE));
  if (!state->largeIcon)
    state->largeIcon = reinterpret_cast<HICON>(LoadImageW(nullptr, path.c_str(), IMAGE_ICON, 32, 32, LR_LOADFROMFILE));
  if (state->smallIcon) SendMessageW(hwnd, WM_SETICON, ICON_SMALL, reinterpret_cast<LPARAM>(state->smallIcon));
  if (state->largeIcon) SendMessageW(hwnd, WM_SETICON, ICON_BIG, reinterpret_cast<LPARAM>(state->largeIcon));
}

// Relocate only to a real, active secondary monitor. Never create an
// off-screen destination or suppress the panel if no other monitor exists.
struct SecondaryMonitorSearch {
  HMONITOR primary = nullptr;
  HMONITOR secondary = nullptr;
};

BOOL CALLBACK FindSecondaryMonitor(HMONITOR monitor, HDC, LPRECT, LPARAM data) {
  auto* search = reinterpret_cast<SecondaryMonitorSearch*>(data);
  if (monitor != search->primary) {
    search->secondary = monitor;
    return FALSE;
  }
  return TRUE;
}

bool PlacePanelOnSecondaryDisplay(HWND hwnd) {
  SecondaryMonitorSearch search;
  POINT origin{};
  search.primary = MonitorFromPoint(origin, MONITOR_DEFAULTTOPRIMARY);
  EnumDisplayMonitors(nullptr, nullptr, FindSecondaryMonitor,
                      reinterpret_cast<LPARAM>(&search));
  if (!search.secondary) {
    // Retain the existing panel on a one-display system; do not force it
    // above the user's working application.
    SetWindowPos(hwnd, HWND_NOTOPMOST, 0, 0, 0, 0,
                 SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE);
    return false;
  }
  MONITORINFO info{};
  info.cbSize = sizeof(info);
  RECT rect{};
  if (!GetMonitorInfoW(search.secondary, &info) || !GetWindowRect(hwnd, &rect))
    return false;
  const int width = rect.right - rect.left;
  const int height = rect.bottom - rect.top;
  const auto& work = info.rcWork;
  if (width <= 0 || height <= 0 || width > work.right - work.left ||
      height > work.bottom - work.top)
    return false;
  return SetWindowPos(hwnd, HWND_NOTOPMOST, work.right - width, work.top,
                      0, 0, SWP_NOSIZE | SWP_NOACTIVATE) != FALSE;
}

void RegisterMirrorChannel(flutter::FlutterViewController* controller) {
  flutter::MethodChannel<> channel(controller->engine()->messenger(),
      "org.rustdesk.rustdesk/native_mirror", &flutter::StandardMethodCodec::GetInstance());
  channel.SetMethodCallHandler([controller](const flutter::MethodCall<>& call,
      std::unique_ptr<flutter::MethodResult<>> result) {
    HWND child = controller->view()->GetNativeWindow();
    HWND hwnd = GetAncestor(child, GA_ROOT);
    if (!hwnd || !IsWindow(hwnd)) { result->Success(false); return; }
    const auto* args = call.arguments();
    if (call.method_name() == "configureMirror") {
      if (!args || !std::holds_alternative<std::string>(*args)) { result->Success(false); return; }
      const auto& title = std::get<std::string>(*args);
      if (title.empty()) { result->Success(false); return; }
      auto* state = GetMirrorWindowState(hwnd, true);
      if (!state) { result->Success(false); return; }
      state->dedicated = true;
      SetWindowLongPtrW(hwnd, GWL_STYLE, GetWindowLongPtrW(hwnd, GWL_STYLE) & ~static_cast<LONG_PTR>(WS_MINIMIZEBOX));
      HMENU menu = GetSystemMenu(hwnd, FALSE);
      if (menu) EnableMenuItem(menu, SC_MINIMIZE, MF_BYCOMMAND | MF_GRAYED);
      DrawMenuBar(hwnd);
      SetWindowPos(hwnd, nullptr, 0, 0, 0, 0,
          SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED);
      if (title == "LaBella Surface Mirror") SetMirrorBrand(hwnd, state);
      result->Success(true);
    } else if (call.method_name() == "mirrorStatus") {
      auto* state = GetMirrorWindowState(hwnd, false);
      if (!args || !std::holds_alternative<int32_t>(*args) || !state || !state->dedicated) {
        result->Success(false); return;
      }
      SetMirrorProgress(hwnd, std::get<int32_t>(*args));
      result->Success(true);
    } else if (call.method_name() == "mirrorPanelSecondaryDisplay") {
      result->Success(PlacePanelOnSecondaryDisplay(hwnd));
    } else if (call.method_name() == "mirrorPanelTray") {
      if (!args || !std::holds_alternative<int32_t>(*args)) { result->Success(false); return; }
      const int owner = std::get<int32_t>(*args);
      auto* state = GetMirrorWindowState(hwnd, owner > 0);
      if (!state) { result->Success(false); return; }
      if (owner <= 0) {
        LeaveMirrorTray(hwnd, state, owner == 0);
        state->owner = 0;
        state->manuallyOpened = false;
        result->Success(false);
        return;
      }
      if (state->owner != owner) {
        LeaveMirrorTray(hwnd, state, true);
        state->owner = owner;
        state->manuallyOpened = false;
      }
      if (state->manuallyOpened) { result->Success(false); return; }
      if (!state->tray) {
        auto data = MirrorTrayData(hwnd);
        // Keep visible local awareness and a way to access every original control.
        if (!data.hIcon || !Shell_NotifyIconW(NIM_ADD, &data)) {
          result->Success(false);
          return;
        }
        state->tray = true;
      }
      ShowWindow(hwnd, SW_HIDE);
      result->Success(true);
    } else {
      result->NotImplemented();
    }
  });
}

}  // namespace

FlutterWindow::FlutterWindow(const flutter::DartProject& project)
    : project_(project) {}

FlutterWindow::~FlutterWindow() {}

bool FlutterWindow::OnCreate() {
  if (!Win32Window::OnCreate()) {
    return false;
  }

  RECT frame = GetClientArea();

  // The size here must match the window dimensions to avoid unnecessary surface
  // creation / destruction in the startup path.
  flutter_controller_ = std::make_unique<flutter::FlutterViewController>(
      frame.right - frame.left, frame.bottom - frame.top, project_);
  // Ensure that basic setup of the controller was successful.
  if (!flutter_controller_->engine() || !flutter_controller_->view()) {
    return false;
  }
  RegisterPlugins(flutter_controller_->engine());
  RegisterMirrorChannel(flutter_controller_.get());

  flutter::MethodChannel<> channel(
    flutter_controller_->engine()->messenger(),
    "org.rustdesk.rustdesk/host",
    &flutter::StandardMethodCodec::GetInstance());

  channel.SetMethodCallHandler(
    [](const flutter::MethodCall<>& call, std::unique_ptr<flutter::MethodResult<>> result) {
      if (call.method_name() == "bumpMouse") {
        auto arguments = call.arguments();

        int dx = 0, dy = 0;

        if (std::holds_alternative<flutter::EncodableMap>(*arguments)) {
          auto argsMap = std::get<flutter::EncodableMap>(*arguments);

          auto dxIt = argsMap.find(flutter::EncodableValue("dx"));
          auto dyIt = argsMap.find(flutter::EncodableValue("dy"));

          if ((dxIt != argsMap.end()) && std::holds_alternative<int>(dxIt->second)) {
            dx = std::get<int>(dxIt->second);
          }
          if ((dyIt != argsMap.end()) && std::holds_alternative<int>(dyIt->second)) {
            dy = std::get<int>(dyIt->second);
          }
        } else if (std::holds_alternative<flutter::EncodableList>(*arguments)) {
          auto argsList = std::get<flutter::EncodableList>(*arguments);

          if ((argsList.size() >= 1) && std::holds_alternative<int>(argsList[0])) {
            dx = std::get<int>(argsList[0]);
          }
          if ((argsList.size() >= 2) && std::holds_alternative<int>(argsList[1])) {
            dy = std::get<int>(argsList[1]);
          }
        }

        bool succeeded = Win32Desktop::BumpMouse(dx, dy);

        result->Success(succeeded);
      }
    });

  DesktopMultiWindowSetWindowCreatedCallback([](void *controller) {
    auto *flutter_view_controller =
        reinterpret_cast<flutter::FlutterViewController *>(controller);
    auto *registry = flutter_view_controller->engine();
    TextureRgbaRendererPluginCApiRegisterWithRegistrar(
        registry->GetRegistrarForPlugin("TextureRgbaRendererPlugin"));
    FlutterGpuTextureRendererPluginCApiRegisterWithRegistrar(
        registry->GetRegistrarForPlugin("FlutterGpuTextureRendererPluginCApi"));
    RegisterMirrorChannel(flutter_view_controller);
  });
  SetChildContent(flutter_controller_->view()->GetNativeWindow());

  // See the comment on kForceRedrawTimerId above.
  flutter_controller_->engine()->SetNextFrameCallback(
      [this]() { first_frame_rendered_ = true; });
  SetTimer(GetHandle(), kForceRedrawTimerId, kForceRedrawIntervalMs, nullptr);

  return true;
}

void FlutterWindow::OnDestroy() {
  KillTimer(GetHandle(), kForceRedrawTimerId);
  if (flutter_controller_) {
    flutter_controller_ = nullptr;
  }

  Win32Window::OnDestroy();
}

LRESULT
FlutterWindow::MessageHandler(HWND hwnd, UINT const message,
                              WPARAM const wparam,
                              LPARAM const lparam) noexcept {
  // Give Flutter, including plugins, an opportunity to handle window messages.
  if (flutter_controller_) {
    std::optional<LRESULT> result =
        flutter_controller_->HandleTopLevelWindowProc(hwnd, message, wparam,
                                                      lparam);
    if (result) {
      return *result;
    }
  }

  switch (message) {
    case WM_FONTCHANGE:
      flutter_controller_->engine()->ReloadSystemFonts();
      break;
    case WM_TIMER:
      if (wparam == kForceRedrawTimerId) {
        if (!flutter_controller_) {
          KillTimer(hwnd, kForceRedrawTimerId);
        } else if (first_frame_rendered_) {
          // A frame was generated, which does not mean it was presented: if a
          // resize was pending, the gate rejected it (see the comment on
          // kForceRedrawTimerId). One child refresh guarantees a present at the
          // current size. Unconditional because gating it bought nothing: the
          // WM_SIZE that CreateWindow() sends already arrives before the first
          // frame, so the flag this used to check was always set by the time we
          // got here. Doing it unconditionally is safe either way - at worst it
          // is one extra nudge, and it is cheap once the engine is running.
          ForceChildRefresh(flutter_controller_->view()->GetNativeWindow());
          KillTimer(hwnd, kForceRedrawTimerId);
        } else if (++force_redraw_tries_ > kForceRedrawMaxTries) {
          // Not std::cerr: the runner only attaches a console when started from
          // one or under a debugger (see main.cpp), and this fires on end-user
          // machines. OutputDebugString is readable with DebugView there.
          OutputDebugStringA(
              "rustdesk: Flutter window did not render its first frame, "
              "giving up.\n");
          KillTimer(hwnd, kForceRedrawTimerId);
        } else if (force_redraw_tries_ <= kForceRedrawCheapTries) {
          flutter_controller_->ForceRedraw();
        } else {
          ForceChildRefresh(flutter_controller_->view()->GetNativeWindow());
        }
        return 0;
      }
      break;
    case WM_SHOWWINDOW:
      // A window created hidden (e.g. the connection manager) may be shown
      // long after the creation-time force-redraw timer has given up, and
      // FancyZones moves windows exactly when they are shown. Re-arm the
      // protection if the first frame still hasn't been rendered by now (see
      // kForceRedrawTimerId).
      if (wparam == TRUE && !first_frame_rendered_ && flutter_controller_) {
        force_redraw_tries_ = 0;
        SetTimer(hwnd, kForceRedrawTimerId, kForceRedrawIntervalMs, nullptr);
      }
      break;
  }

  return Win32Window::MessageHandler(hwnd, message, wparam, lparam);
}
