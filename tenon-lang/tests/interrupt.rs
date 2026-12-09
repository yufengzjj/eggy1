//! Ctrl-C while `tenon repl` runs an item ends the process (`docs/repl.md` 3).

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

const ITEMS: &str = "(def (spin n:num) (if (n < 2) 1 (spin (n - 1)) + (spin (n - 2)) n))\n(print \"started\") |> (spin 60)\n";

#[test]
fn ctrl_c_during_a_run_ends_the_process() {
    let mut child = spawn();
    child.stdin.as_mut().unwrap().write_all(ITEMS.as_bytes()).unwrap();
    let stderr = BufReader::new(child.stderr.take().unwrap());
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        for line in stderr.lines().map_while(Result::ok) {
            let _ = tx.send(line);
        }
    });
    match rx.recv_timeout(Duration::from_secs(60)) {
        Ok(l) if l == "started" => {}
        Ok(l) => panic!("unexpected stderr: {l}"),
        Err(e) => panic!("no run started: {e}"),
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

fn spawn() -> Child {
    let mut c = Command::new(env!("CARGO_BIN_EXE_tenon"));
    c.arg("repl").stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped());
    c.spawn().unwrap()
}

fn interrupt(child: &Child) {
    let ok = Command::new("kill").args(["-INT", &child.id().to_string()]).status().unwrap();
    assert!(ok.success());
}

fn by_ctrl_c(s: ExitStatus) -> bool {
    std::os::unix::process::ExitStatusExt::signal(&s) == Some(2)
}
