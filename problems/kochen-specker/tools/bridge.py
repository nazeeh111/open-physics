"""Replay a supplement against the verified common cover on 49 old directions."""
import subprocess,lzma,json,sys,re,hashlib
from pathlib import Path
from outercheck import H,rows,BASE
from shells import check
if not __debug__:raise SystemExit('Enable assertions')
def replay(k,patterns=None,working=None):
    kind,info,steps=next(rows('small'))
    assert kind=='a' and info==[]
    stats,marks=check(H,kind,(),steps,with_marks=True)
    print('Common cover',stats,flush=True)
    witness=sorted(marks.items())
    assert stats[1]==len(witness)
    if patterns is None:
        q=subprocess.run([f'scratch/outer{k}'],capture_output=True,check=True)
        print(q.stderr.decode(),end='',flush=True)
        patterns=q.stdout
    print('Coordinate list SHA256',hashlib.sha256(patterns).hexdigest(),flush=True)
    cases=patterns.splitlines()
    assert len(cases)==len(set(cases))>0
    payload=bytearray(f'{len(cases)} {k} {len(witness)}\n'.encode())
    for a,b,c in H:payload.extend(f'{a} {b} {c}\n'.encode())
    for x,y in witness:payload.extend(f'{x} {y}\n'.encode())
    source=open(working,'rb') if working else lzma.open(BASE/f'm{k}.xz','rb')
    with source as f:
        for j,line in enumerate(cases,1):
            assert len(list(map(int,line.split())))==3*k
            payload.extend(line+b'\n')
            header=f.readline();assert header==f'G {j}\n'.encode();payload.extend(header)
            while True:
                data=f.readline();assert data
                payload.extend(data)
                if data.startswith(b'E '):break
        assert not f.read()
    r=subprocess.run(['scratch/margins'],input=payload,capture_output=True,check=True)
    assert re.fullmatch(fr'END {len(cases)} cases \d+ blocks \d+ explicit colourings \d+ extensions\n',r.stdout.decode())
    print(r.stdout.decode(),end='',flush=True)
if __name__=='__main__':replay(int(sys.argv[1]))
