"""Reproduce the exact arithmetic checks from the paper. Python 3.10+."""

import subprocess
import sys
import tempfile
from pathlib import Path
import os

root = Path(__file__).resolve().parent
for script in (
    "verify_counterexample.py",
    "verify_limit.py",
    "verify.py",
    "degrees.py",
    "separate.py",
):
    print("Checking", script, flush=True)
    subprocess.run([sys.executable, "-I", "-S", str(root / script)], check=True)
if "--standard-only" not in sys.argv:
    print("Checking the collective attack", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        src = root / "collective"
        lib = Path(tmp) / "kernel.so"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-shared",
                "-fPIC",
                str(src / "kernel.cpp"),
                "-o",
                str(lib),
            ],
            check=True,
        )
        subprocess.run(
            [sys.executable, "-u", str(src / "verify_collective.py"), str(lib)],
            check=True,
        )
print("All requested arithmetic checks passed.")
