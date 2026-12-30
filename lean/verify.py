"""Rebuild the selected Lean sources and replay their safe declarations."""
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
os.chdir(here)
lean = os.environ.get("LEAN_EXE", "lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.19.0," not in version:
    raise SystemExit("Expected Lean 4.19.0")
files = {f.stem: f for f in Path("src").glob("*.lean")}
order = []
started = set()

def visit(name):
    if name in order:
        return
    if name in started:
        raise SystemExit(f"Circular import at {name}")
    started.add(name)
    src = files[name].read_text(encoding="utf-8-sig")
    for dep in re.findall(r"^import\s+([.\w]+)", src, re.M):
        if dep.split(".")[0] not in ("Mathlib", "Std", "Lean", "Init"):
            visit(dep)
    order.append(name)

entry = Path("roots.txt").read_text(encoding="utf-8").splitlines()
theorems = []
for line in entry:
    mod, *names = line.split()
    visit(mod)
    theorems.extend(names)
if set(order) != set(files):
    raise SystemExit("Unexpected sources outside the import closure")
print(f"{len(order)} local modules, {len(theorems)} entry theorems", flush=True)
build = Path("build")
build.mkdir(exist_ok=True)
os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build.resolve()),os.getenv("LEAN_PATH")]))
if sys.argv[1:] not in ([], ["--replay"]):
    raise SystemExit("Usage: python verify.py [--replay]")
if len(sys.argv) == 1:
    for name in order:
        run = subprocess.run([lean,"-j","1","-t","0","-R","src","-o",
            str(build/(name+".olean")),str(files[name])],
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        (build/(name+".log")).write_text(run.stdout,encoding="utf-8")
        audits = re.findall(r"depends on axioms: \[([^\]]*)\]",run.stdout,re.S)
        extra = {x.strip() for a in audits for x in a.split(",")} - {"propext","Classical.choice","Quot.sound"}
        if run.returncode or extra or "sorryAx" in run.stdout or "declaration uses 'sorry'" in run.stdout:
            print(run.stdout)
            raise SystemExit(run.returncode or 1)
        print(name, "OK",flush=True)
subprocess.run([lean,"-j","1","--run","ReplayProofs.lean",*order,"ROOTS",*theorems],check=True)
