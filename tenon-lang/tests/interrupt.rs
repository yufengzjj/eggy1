//! Ctrl-C while `tenon repl` runs an item ends the process (`docs/repl.md` 3).

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

const ITEMS: &str = "(def (spin n:num) (if (n < 2) 1 (spin (n - 1)) + (spin (n - 2)) n))\n(print \"started\") |> (spin 60)\n";

#[test]
fn ctrl_c_during_a_run_ends_the_process() {
    #[cfg(windows)]
    if let Ok(pid) = std::env::var(win::HELPER) {
        win::send_ctrl_c(pid.parse().expect("a process id"));
        return;
    }
    let mut child = spawn();
    child.stdin.as_mut().unwrap().write_all(ITEMS.as_bytes()).unwrap();
    let stderr = BufReader::new(child.stderr.take().unwrap());
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        for line in stderr.lines().map_while(Result::ok) {
            let _ = tx.send(line);
        }
    });
    let deadline = Instant::now() + Duration::from_secs(60);
    loop {
        match rx.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
            Ok(l) if l == "started" => break,
            Ok(l) => panic!("unexpected stderr: {l}"),
            Err(e) => panic!("no run started: {e}"),
        }
    }
    std::thread::sleep(Duration::from_millis(200));
    assert!(child.try_wait().unwrap().is_none(), "the run goes on until interrupted");
    interrupt(&child);
    let status = wait(&mut child, Duration::from_secs(30)).unwrap_or_else(|| {
        let _ = child.kill();
        panic!("the process goes on after Ctrl-C")
    });
    assert!(by_ctrl_c(status), "{status:?}");
}

fn wait(child: &mut Child, limit: Duration) -> Option<ExitStatus> {
    let end = Instant::now() + limit;
    while Instant::now() < end {
        if let Some(s) = child.try_wait().unwrap() {
            return Some(s);
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    None
}

#[cfg(unix)]
fn spawn() -> Child {
    let mut c = Command::new(env!("CARGO_BIN_EXE_tenon"));
    c.arg("repl").stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped());
    c.spawn().unwrap()
}

#[cfg(unix)]
fn interrupt(child: &Child) {
    let ok = Command::new("kill").args(["-INT", &child.id().to_string()]).status().unwrap();
    assert!(ok.success());
}

#[cfg(unix)]
fn by_ctrl_c(s: ExitStatus) -> bool {
    std::os::unix::process::ExitStatusExt::signal(&s) == Some(2)
}

/// A child given a console of its own, without a window; a helper (this test run again) joins
/// that console and sends Ctrl-C to it, which a process can only do on its own console.
#[cfg(windows)]
mod win {
    pub(super) const HELPER: &str = "TENON_TEST_CTRL_C_TO";

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn FreeConsole() -> i32;
        fn AttachConsole(pid: u32) -> i32;
        fn SetConsoleCtrlHandler(handler: Option<unsafe extern "system" fn(u32) -> i32>, add: i32) -> i32;
        fn GenerateConsoleCtrlEvent(event: u32, group: u32) -> i32;
    }

    /// Ctrl-C handled as by default in the children made after, which inherit whether it is
    /// ignored (a parent such as cargo may ignore it).
    pub(super) fn default_ctrl_c() {
        // SAFETY: a plain Win32 call.
        assert_ne!(unsafe { SetConsoleCtrlHandler(None, 0) }, 0);
    }

    pub(super) fn send_ctrl_c(pid: u32) {
        // SAFETY: plain Win32 calls with no pointers; the helper ignores the Ctrl-C it sends.
        unsafe {
            FreeConsole();
            assert_ne!(AttachConsole(pid), 0, "attach to the console of {pid}");
            assert_ne!(SetConsoleCtrlHandler(None, 1), 0);
            assert_ne!(GenerateConsoleCtrlEvent(0, 0), 0);
        }
    }
}

#[cfg(windows)]
fn spawn() -> Child {
    use std::os::windows::process::CommandExt;
    const CREATE_NO_WINDOW: u32 = 0x0800_0000;
    win::default_ctrl_c();
    let mut c = Command::new(env!("CARGO_BIN_EXE_tenon"));
    c.arg("repl").stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped()).creation_flags(CREATE_NO_WINDOW);
    c.spawn().unwrap()
}

#[cfg(windows)]
fn interrupt(child: &Child) {
    let me = std::env::current_exe().unwrap();
    let helper = Command::new(me)
        .args(["--exact", "ctrl_c_during_a_run_ends_the_process", "--test-threads=1"])
        .env(win::HELPER, child.id().to_string())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert!(helper.success(), "the helper sent Ctrl-C");
}

#[cfg(windows)]
fn by_ctrl_c(s: ExitStatus) -> bool {
    const STATUS_CONTROL_C_EXIT: u32 = 0xC000_013A;
    s.code().map(|c| c as u32) == Some(STATUS_CONTROL_C_EXIT)
}
