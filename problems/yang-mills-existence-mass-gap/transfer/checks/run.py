"""Replay the local arithmetic and challenge fixtures. No network access needed.

Use --sources tmp --prior <path-to-prior-paper-directory> to include all
external file and quoted-region checks. Use --out DIR to write new logs.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sources",type=Path)
    ap.add_argument("--prior",type=Path)
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    if sys.version_info<(3,11): raise SystemExit("Use Python 3.11 or newer.")
    if args.out: args.out.mkdir(parents=True,exist_ok=True)
    manifest={}
    for target in sorted((root/"checks").glob("*.py")):
        name=target.stem
        if name=="run" or (name=="sources" and not args.sources): continue
        cmd=[sys.executable,"-IB",str(target)]
        if name=="sources": cmd.append(str(args.sources.resolve()))
        if name in ("pressure","probes","complex","components") and args.sources: cmd.extend(["--sources",str(args.sources.resolve())])
        if name in ("stress_flow","ward") and args.sources:
            cmd.extend(["--source",str(args.sources.resolve()/"november"/"lean")])
        if name in ("crossover","pressure") and args.prior:
            cmd.extend(["--prior",str(args.prior.resolve())])
        print("Running",name,file=sys.stderr,flush=True)
        result=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=result.stdout
        if result.returncode or not log.strip():
            print(log.decode(errors="replace"),file=sys.stderr)
            raise SystemExit(f"Incomplete verification for {name}, code {result.returncode}")
        if args.out: (args.out/(name+".log")).write_bytes(log)
        else: print(log.decode(),end='')
        manifest[name]={"source":hashlib.sha256(target.read_bytes()).hexdigest(),
                        "output":hashlib.sha256(log).hexdigest()}
    record={"python":sys.version.split()[0],"archive_checks":bool(args.sources),
            "prior_checks":bool(args.prior),"tests":manifest}
    if args.out: (args.out/'results.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
    print(f"Passed {len(manifest)} local scripts.",file=sys.stderr)

if __name__=='__main__': main()
