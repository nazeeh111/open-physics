"""Fold Lean diagnostics into GitHub's per-file annotations."""
import collections
import re
import sys
from pathlib import Path

def show(kind, name, line, msg):
    data = msg.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print(f"::{kind} file=problems/battery-locality/lean/{name},line={line}::{data}")

groups = collections.defaultdict(list)
where = {}
accept = []
seen = None
output = Path(sys.argv[1]).read_text(errors="replace")
for raw in output.splitlines():
    line = re.sub(r"\x1b\[[0-9;]*m", "", raw)
    match = re.search(r"(?:^|/|\s)(Battery/[A-Za-z0-9_]+\.lean|Acceptance\.lean|Battery\.lean):(\d+):(\d+):",line)
    if match:
        seen = match[1]
        where.setdefault(seen, match[2])
    elif re.match(r"^(?:✖|✔|⚠|ℹ|trace:|Some required builds|error: Lean|error: build|info:)",line):
        seen = None
    if seen:
        groups[seen].append(line)
    if re.match(r"^'Battery\.[A-Za-z0-9_.]+' (?:depends on axioms|does not depend)", line):
        accept.append(line)
for name, lines in groups.items():
    msg = "\n".join(lines)
    kind = "error" if "error:" in msg else "warning"
    # A single annotation displays only the first 4 KiB on GitHub.
    chunk = []
    for line in lines:
        if chunk and len(("\n".join(chunk + [line])).encode()) > 3650:
            show(kind, name, where[name], "\n".join(chunk))
            chunk = []
        chunk.append(line)
    if chunk:
        show(kind, name, where[name], "\n".join(chunk))
if accept:
    show("notice", "Acceptance.lean", 1, "\n".join(accept))
