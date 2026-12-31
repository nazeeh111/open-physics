#!/usr/bin/env python3
"""Validate the local reader paths and Markdown equations."""
from pathlib import Path
import re
root=Path(__file__).resolve().parent
errors=[]
links=0
files=[p for p in root.rglob('*.md') if '.lake' not in p.parts]
for f in files:
    s=f.read_text()
    plain=re.sub(r'\$\$.*?\$\$|\$[^$]+\$', '',s,flags=re.S)
    for m in re.finditer(r'\]\(([^)\n]+)\)',plain):
        dest=m[1].split('#')[0]
        if not dest or '://' in dest or dest.startswith('mailto:'):continue
        links+=1
        p=f.parent/dest
        if not p.is_file() and not p.is_dir():errors.append((str(f.relative_to(root)),dest))
    s=re.sub(r'(?ms)^(?:```|~~~).*?^(?:```|~~~).*?$','',s)
    s=re.sub(r'`[^`\n]*`','',s)
    for n,chunk in enumerate(s.split('$$')):
        if n%2==0 and chunk.count('$')%2:errors.append((str(f.relative_to(root)),n,'unmatched inline math'))
    if s.count('$$')%2:errors.append((str(f.relative_to(root)),'unmatched display math'))
if errors:
    for msg in errors:print(*msg)
    raise SystemExit(1)
print(f"{len(files)} Markdown files and {links} local links checked")
