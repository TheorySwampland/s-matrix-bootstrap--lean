"""Serial Lean checker. Invoke with uv run --no-project work/check.py <argument>.

An output-relative Lean file is compiled; ../draft/… and ../work/… are checked only.
Use 'lake …' for a serial Lake operation. The project and the cache remain separate.
"""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic, strftime, gmtime

unit = Path(__file__).resolve().parent.parent
os.chdir(unit / "output")
os.environ["LEAN_NUM_THREADS"] = "1"
cache = unit / ".cache"
cache.mkdir(exist_ok=True)
args = sys.argv[1:]
if not args:
    sys.exit(__doc__)
with (cache / "queue.lock").open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    path = cache / "LEAN_PATH"
    if args[0] == "lake":
        command = args
    else:
        if not path.exists():
            path.write_bytes(subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"]))
        os.environ["LEAN_PATH"] = path.read_text().strip()
        command = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        src = Path(args[0])
        if src.suffix == ".lean" and src.is_file() and src.resolve().is_relative_to(Path.cwd()):
            target = Path(".lake/build/lib/lean") / src.resolve().relative_to(Path.cwd())
            target.parent.mkdir(parents=True, exist_ok=True)
            command.extend(["-o", str(target.with_suffix(".olean")), "-i", str(target.with_suffix(".ilean"))])
        command.extend(args)
    # Only the local queue head takes a ticket on the shared analysis machine.
    # On other machines this private workspace path is absent.
    shared = Path("/Users/Reiko/Project/Research/research-discussion/zoo/resource")
    if shared.is_dir() and Path("/usr/bin/lockf").exists():
        command = ["/usr/bin/lockf", "-k", str(shared / "ising.lock"),
                   "/usr/bin/nice", "-n", "12", "/usr/bin/env", "LEAN_NUM_THREADS=1", *command]
    start = monotonic()
    code = subprocess.call(command, pass_fds=(lock.fileno(),))
    with (cache / "check.tsv").open("a") as log:
        print(strftime("%Y-%m-%dT%H:%M:%SZ", gmtime()), code, round(monotonic() - start, 2),
              *args, file=log, sep="\t")
    sys.exit(code)
