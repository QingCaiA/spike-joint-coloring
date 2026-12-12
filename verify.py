"""Rebuild the Lean project in an empty directory and audit the import graph."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
lib = [Path("Joint.lean")] + sorted(p.relative_to(root) for d in ("Spike", "Solution", "Last", "Joint")
                                     for p in (root/d).glob("*.lean"))
inputs = lib + [Path(n) for n in ("Audit.lean", "Statements.lean", "lean-toolchain",
    "lakefile.toml", "lake-manifest.json", "verify.py")]
if json.loads((root/"lake-manifest.json").read_text())["packages"]:
    sys.exit("unexpected dependency")
names = []
commands = ["import Joint\n"]
for path in lib:
    source = (root/path).read_text(encoding="utf8")
    reject = (r"\b(axiom|sorry|sorryAx|admit|native_decide|unsafe|partial|ofReduceBool|"
              r"ofReduceNat|skipKernelTC|implemented_by|extern|run_cmd|run_tac|trustCompiler)\b")
    if re.search(reject,source):
        sys.exit(f"unexpected token in {path}")
    stack = []
    commands.append(f"-- {path.as_posix()}")
    for kind, name in re.findall(r"^(namespace|end|theorem) ([\w.]+)",source,re.M):
        if kind == "namespace":
            stack.append(name)
        elif kind == "end":
            if stack.pop() != name:
                sys.exit(f"namespace mismatch in {path}")
        else:
            full = ".".join(stack+[name])
            names.append(full)
            commands.extend(["#check "+full, "#print axioms "+full])
    if stack:
        sys.exit(f"unclosed namespace in {path}")
commands.extend(["", "#print Spike.SquareAdj", "#print Spike.SquareCan", "#print Spike.SquareExact",
                 "#print Spike.SquareMulti", "#print Spike.ratio", "#print Spike.value",
                 "#print Spike.Ban", "#print Spike.Adj", "#print Spike.Rectangle.member",
                 "#print Spike.Rectangle.point", "#print Spike.Rectangle.boxPeriod",
                 "#print Spike.Rectangle.boxCount", "#print Spike.SquarePeriod",
                 "#print Spike.DoublePeriodExact", "#print Spike.Period", "#print Spike.Proper",
                 "#print Spike.IdealStep", "#print Spike.Orbit.Linked", "#print Spike.Defects",
                 "#print Spike.Orbit.radius", "#print Spike.Gap.give", "#print Spike.Gap.cost",
                 "#print Spike.Gap.Model", "#print Spike.Orbit.Lift"])
statements = "\n".join(commands)+"\n"
if "--make-statements" in sys.argv:
    (root/"Statements.lean").write_bytes(statements.encode())
    print(len(names), "public theorems")
    sys.exit()
if (root/"Statements.lean").read_text(encoding="utf8") != statements:
    sys.exit("statement inventory mismatch")
logs = {}
pin = "e0b28186f69776b5c22899ec90dd93407912b87f"
logs["baseline"] = "QingCaiA/spike-last-residue " + pin + " (LF)\n"
for path in lib:
    if path.parts[0] not in ("Spike", "Solution", "Last"):
        continue
    blob = (root / path).read_bytes().replace(b"\r\n", b"\n")
    sha = hashlib.sha1(b"blob " + str(len(blob)).encode() + b"\0" + blob).hexdigest()
    logs["baseline"] += f"{sha}  {path.as_posix()}\n"
    if "--baseline" in sys.argv:
        old = sys.argv[sys.argv.index("--baseline")+1]
        expected = subprocess.check_output(["git", "-C", old, "rev-parse", f"{pin}:{path.as_posix()}"]).decode().strip()
        if sha != expected:
            sys.exit(f"upstream blob mismatch {path}")
if "--baseline" not in sys.argv and (root/"verification/baseline.txt").read_text("utf8") != logs["baseline"]:
    sys.exit("pinned source hashes changed")

env = os.environ.copy()
env.pop("LEAN_PATH",None)
env.pop("LEAN_SRC_PATH",None)
env["LEAN_NUM_THREADS"] = "1"

with tempfile.TemporaryDirectory(dir=root,prefix=".check-") as d:
    tmp = Path(d)
    for p in inputs:
        (tmp/p).parent.mkdir(exist_ok=True)
        (tmp/p).write_bytes((root/p).read_bytes().replace(b"\r\n",b"\n"))
    def run(cmd,*checks):
        print("+",cmd,flush=True)
        r = subprocess.run(cmd.split(),cwd=tmp,env=env,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
        out = r.stdout
        if (r.returncode or any(w in out for w in ["error:","warning:","sorryAx"])
            or any(w not in out for w in checks)):
            sys.exit(out[-5000:]+"\nfailed "+cmd)
        return "$ "+cmd+"\n"+out.strip()+"\nexit 0\n"

    logs["build"] = run("lean --version","4.36.0","611c117b")+run("lake --version","4.36.0")
    logs["build"] += run("lake build","Build completed successfully")
    logs["statements"] = run("lake env lean Statements.lean",*["'"+n+"'" for n in names])
    logs["axioms"] = run("lake env lean Audit.lean", f"PASS {len(lib)} modules,",
                          *["MODULE "+".".join(p.with_suffix("").parts)+" (" for p in lib])
    logs["replay"] = run("lake env leanchecker --fresh --verbose Joint",
                         "replaying Joint with --fresh")
    for key, output in logs.items():
        if re.search(r"(?i)([a-z]:[\\/]|/(?:Users|home|tmp)/)",output):
            sys.exit(f"local path in {key}")
    logs["sha256"] = "".join(hashlib.sha256((tmp/p).read_bytes()).hexdigest()+"  "+
                             p.as_posix()+"\n" for p in inputs)
if "--record" in sys.argv:
    out = root/"verification"
    out.mkdir(exist_ok=True)
    for name, data in logs.items():
        (out/(name+".txt")).write_bytes(data.encode("utf8"))
print("PASS",len(names),"public theorems with types and axiom reports")
print(logs["axioms"].splitlines()[-2])
print("PASS fresh kernel replay")
