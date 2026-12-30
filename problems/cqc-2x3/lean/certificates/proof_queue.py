"""Restartable Lean builds for the finite cover, on a trusted local checkout.

A receipt only allows the same local build to continue after an interruption.
No receipt is imported into Lean. Start in a new directory for a clean replay.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import fcntl
import json
import os
import re
import subprocess
import tempfile

from cap_replay import ROOT, require, validate_report


def digest(path):
    result = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            result.update(chunk)
    return result.hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, ensure_ascii=False, indent=1)+"\n").encode()


def keep(path, data):
    """A successful stage is immutable. Never overwrite a different result."""
    require(not path.is_symlink(), f"unexpected link {path}")
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, f"changed {path}")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
        tmp = Path(f.name)
    try:
        os.link(tmp, path)
    finally:
        tmp.unlink()


def sources(src, order):
    require(order and len(set(order)) == len(order), "duplicate or empty plan")
    require(all(re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", n) for n in order), "module name")
    # The rectangle generator also writes TileIndex, a byte-for-byte
    # readback of a Lake prerequisite. It is not a second proof module.
    extra = {f.stem for f in src.glob("*.lean")} - set(order)
    for n in extra:
        f = src/(n+".lean")
        require(n == "TileIndex" and not f.is_symlink() and
                digest(f) == digest(ROOT/"CQC"/f.name), "unexpected generated source "+n)
    seen, planned, graph = set(), set(order), {}
    for name in order:
        path = src/(name+".lean")
        require(path.is_file() and not path.is_symlink(), f"invalid source {name}")
        text = path.read_text()
        deps = re.findall(r"^import CQC\.([A-Za-z0-9_]+)\s*$", text, re.M)
        require((set(deps) & planned) <= seen, "dependency out of order: "+name)
        graph[name] = dict(sha=digest(path), imports=deps)
        seen.add(name)
    return graph


@contextmanager
def exclusive(dest):
    """One controller per directory. Workers write separate modules."""
    with (dest/".build.lock").open("a") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def seed(dest, graph, original):
    """Link only the Lake prerequisites. Generated proofs cannot come from Lake."""
    lib = dest/"lib/CQC"
    lib.mkdir(parents=True, exist_ok=True)
    require(original.is_dir(), "run lake build CQC before compiling")
    external = {}
    for path in sorted(original.rglob("*.olean")):
        if path.stem in graph:
            continue
        relative = path.relative_to(original)
        f = lib/relative
        f.parent.mkdir(parents=True, exist_ok=True)
        if not f.exists() and not f.is_symlink():
            f.symlink_to(path)
        require(f.is_symlink() and f.resolve(strict=True) == path.resolve(strict=True),
                "different library link "+str(f))
        external[str(relative)] = digest(path)
    for data in graph.values():
        for dep in data["imports"]:
            require(dep in graph or dep+".olean" in external, "missing import "+dep)
    allowed = set(external) | {n+".olean" for n in graph}
    require({str(f.relative_to(lib)) for f in lib.rglob("*.olean")} <= allowed,
            "unexpected build outputs")
    return external


def build(dest, order, expected, jobs=1, original=None):
    """Run under lake env. Check the reports in plan order, even with parallel jobs."""
    require(type(jobs) is int and jobs >= 1, "positive number of workers required")
    if original is None:
        original = ROOT/".lake/build/lib/lean/CQC"
    with exclusive(dest):
        graph = sources(dest/"CQC", order)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = str(dest/"lib")+os.pathsep+env.get("LEAN_PATH", "")
        ver = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
        require(re.search(r"\bversion 4\.19\.0\b", ver), "use the pinned compiler")
        flags = ["-j1", "-s131072", "-DwarningAsError=true", "--root="+str(dest)]
        fixed = seed(dest, graph, original)
        meta = dict(compiler=ver, flags=flags, order=order, graph=graph, library=fixed,
                    manifest=digest(ROOT/"lake-manifest.json"), path=env["LEAN_PATH"],
                    expected=sha256(expected).hexdigest())
        keep(dest/"inputs.json", encode(meta))
        for subdir in ["log", "ok", "attempts"]:
            (dest/subdir).mkdir(exist_ok=True)
        run = Run(dest, env, flags, graph)
        run.execute(order, jobs)
        require(graph == sources(dest/"CQC", order), "sources changed during replay")
        require(fixed == seed(dest, graph, original), "prerequisites changed during replay")
        reports = b"".join(run.read(n) for n in order)
        require(reports.startswith(expected), "published dependency reports differ")
        keep(dest/"reports.txt", reports)
        return reports


class Run:
    def __init__(self, dest, env, flags, graph):
        self.dest, self.env, self.flags, self.graph = dest, env, flags, graph

    def files(self, n):
        return (self.dest/"CQC"/(n+".lean"), self.dest/"lib/CQC"/(n+".olean"),
                self.dest/"log"/(n+".txt"), self.dest/"ok"/(n+".json"))

    def receipt(self, n):
        src, obj, log, _ = self.files(n)
        require(all(f.is_file() and not f.is_symlink() for f in (src, obj, log)),
                "missing or linked artifact "+n)
        require(digest(src) == self.graph[n]["sha"] and obj.stat().st_size > 0, n)
        validate_report(src, log.read_text())
        deps = {d: digest(self.files(d)[1]) for d in self.graph[n]["imports"] if d in self.graph}
        return encode(dict(source=self.graph[n]["sha"], imports=deps,
                           object=digest(obj), report=digest(log)))

    def read(self, n):
        _, _, log, ok = self.files(n)
        require(ok.is_file() and not ok.is_symlink() and ok.read_bytes() == self.receipt(n),
                "changed or incomplete result "+n)
        return log.read_bytes()

    def check(self, n):
        src, obj, log, ok = self.files(n)
        if ok.exists():
            self.read(n)
            print("Rechecked receipt for", n, flush=True)
            return
        require(not obj.is_symlink() and not log.is_symlink(), "unexpected link "+n)
        require(digest(src) == self.graph[n]["sha"], "changed source "+n)
        print("Checking", n, flush=True)
        # A terminated compiler leaves no completed receipt. Its saved log can
        # be inspected, and a retry starts under a different temporary name.
        with tempfile.NamedTemporaryFile(prefix=n+"-", suffix=".olean", delete=False,
                                         dir=self.dest/"attempts") as tmp:
            out = Path(tmp.name)
        try:
            cmd = ["lean", *self.flags, "-o", str(out), str(src)]
            reply = subprocess.run(cmd, cwd=ROOT, env=self.env, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT)
            if reply.returncode != 0 or not out.is_file() or out.stat().st_size == 0:
                failed = out.with_suffix(".txt")
                keep(failed, reply.stdout)
                raise RuntimeError("Lean rejected "+n+", see "+str(failed))
            validate_report(src, reply.stdout.decode())
            os.replace(out, obj)
        finally:
            out.unlink(missing_ok=True)
        keep(log, reply.stdout)
        keep(ok, self.receipt(n))
        print("Accepted", n, flush=True)

    def execute(self, order, jobs):
        todo, done, active = list(order), set(), {}
        needs = {n: set(g["imports"]).intersection(self.graph) for n, g in self.graph.items()}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while todo or active:
                for n in list(todo):
                    if len(active) == jobs:
                        break
                    if needs[n] <= done:
                        todo.remove(n)
                        active[pool.submit(self.check, n)] = n
                require(active, "cyclic or incomplete dependency graph")
                finished, _ = wait(active, return_when=FIRST_COMPLETED)
                for task in finished:
                    task.result()
                    done.add(active.pop(task))
