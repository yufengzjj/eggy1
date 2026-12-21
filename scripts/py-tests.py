"""Builds the Python module eggy1 into a virtualenv under target/, checks its stub py/eggy1.pyi and
runs its tests; with --stubs, writes the stub instead of running the tests.

python -I scripts/py-tests.py [PYTEST ARGS...]
"""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VENV = ROOT / "target" / "py-venv"
CRATES = [ROOT / "py"]


def stubs_script():
    """tenon-py's stubs.py, in the crate tenon-py the module depends on."""
    meta = subprocess.run(["cargo", "metadata", "-q", "--format-version", "1", "--manifest-path", str(ROOT / "py" / "Cargo.toml")], capture_output=True, text=True, check=True)
    manifest = next(p["manifest_path"] for p in json.loads(meta.stdout)["packages"] if p["name"] == "tenon-py")
    return str(Path(manifest).parent / "stubs.py")


def main():
    bin_dir = VENV / ("Scripts" if os.name == "nt" else "bin")
    python = bin_dir / ("python.exe" if os.name == "nt" else "python")
    if not python.exists():
        subprocess.run([sys.executable, "-m", "venv", "--system-site-packages", str(VENV)], check=True)
    env = dict(os.environ, VIRTUAL_ENV=str(VENV), PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}")
    env.pop("CONDA_PREFIX", None)
    for package in ["pytest", "maturin"]:
        if subprocess.run([str(python), "-m", package, "--version"], env=env, capture_output=True).returncode != 0:
            subprocess.run([str(python), "-m", "pip", "install", "-q", package], env=env, check=True)
    args = [a for a in sys.argv[1:] if a != "--stubs"]
    crates = CRATES
    for crate in crates:
        subprocess.run([str(python), "-m", "maturin", "develop", "-q", "--release", "-m", str(crate / "Cargo.toml")], env=env, check=True)
    check = [] if "--stubs" in sys.argv else ["--check"]
    if subprocess.run([str(python), "-I", stubs_script(), str(ROOT / "py" / "Cargo.toml"), "eggy1", str(ROOT / "py" / "eggy1.pyi"), *check], env=env).returncode != 0:
        sys.exit(1)
    if not check:
        return
    tests = [str(c / "tests") for c in crates]
    sys.exit(subprocess.run([str(python), "-m", "pytest", "-q", *tests, *args], env=env, cwd=ROOT).returncode)


if __name__ == "__main__":
    main()
