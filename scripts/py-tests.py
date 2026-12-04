"""Builds the Python modules tenon and eggy1 into a virtualenv under target/ and runs their tests.

python -I scripts/py-tests.py [PYTEST ARGS...]
"""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VENV = ROOT / "target" / "py-venv"
CRATES = [ROOT / "tenon-lang" / "tenon-py", ROOT / "py"]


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
    for crate in CRATES:
        subprocess.run([str(python), "-m", "maturin", "develop", "-q", "--release", "-m", str(crate / "Cargo.toml")], env=env, check=True)
    tests = [str(c / "tests") for c in CRATES]
    sys.exit(subprocess.run([str(python), "-m", "pytest", "-q", *tests, *sys.argv[1:]], env=env, cwd=ROOT).returncode)


if __name__ == "__main__":
    main()
