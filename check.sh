#!/bin/sh
# Run from the package root with Lean 4.19.0 on PATH or set LEAN.
set -eu
exec python3 -B - <<'PY'
from pathlib import Path
import os, re, shutil, subprocess, tempfile
lean = shutil.which(os.environ.get("LEAN") or "lean")
if not lean:
    raise SystemExit("Set LEAN to the Lean 4.19.0 executable.")
lean = str(Path(lean).resolve()) if not Path(lean).is_symlink() else os.path.abspath(lean)
version = subprocess.check_output([lean, "--version"], text=True)
print(version.strip())
if "version 4.19.0," not in version:
    raise SystemExit("Expected Lean 4.19.0")
modules = "Binary Bounds Exact Midpoint Move Twelve Upper".split()
native = set("".split())
expected = set("Twelve.construction Twelve.adjacent Twelve.coefficient36 Twelve.controls Twelve.high_pair".split())
if {f.stem for f in Path("lean").glob("*.lean")} != set(modules):
    raise SystemExit("Unexpected module list")
forbidden = r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|ofReduceBool|notation|infix[lr]?|postfix|prefix|syntax|macro|macro_rules|elab|elab_rules|run_tac|run_cmd|initialize|unsafeCast|opaque|unif_hint|declare_syntax_cat|compile_inductive)\b|[\u200b-\u200f\u202a-\u202e\u2066-\u2069]"
seen = set()
with tempfile.TemporaryDirectory(dir=".") as tmp:
    env = dict(os.environ, LEAN_PATH=".", LEAN_NUM_THREADS="1")
    for mod in modules:
        path = Path("lean", mod + ".lean")
        src = path.read_text()
        hit = re.search(forbidden, src)
        if hit or (not native and "native_decide" in src):
            raise SystemExit("Unexpected source construct in " + str(path))
        shutil.copyfile(path, Path(tmp, path.name))
        print("Checking", mod, flush=True)
        result = subprocess.run([lean, "-j1", "-o", mod + ".olean", path.name],
            cwd=tmp, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode or "warning:" in result.stdout:
            raise SystemExit("Build failed in " + mod)
        reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", result.stdout, re.M)
        if len(reports) != src.count("#print axioms"):
            raise SystemExit("Missing axiom report in " + mod)
        for name, deps in reports:
            extra = set(deps.split(", ")) - {"", "propext", "Classical.choice", "Quot.sound"}
            if extra != ({"Lean.ofReduceBool"} if name in native else set()):
                raise SystemExit("Unexpected dependencies for " + name)
            seen.add(name)
if expected - seen:
    raise SystemExit("Missing axiom reports for " + str(expected - seen))
print("Lean checks passed.")
PY
