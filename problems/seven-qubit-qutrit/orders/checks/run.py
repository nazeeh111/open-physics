"""Replay all order restrictions from the supplied integer data."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import screen,pairs,third,fourth

THREE={(5,"002"),(6,"001"),(6,"011"),(6,"012"),(6,"112"),
       (7,"012"),(7,"022")}
FOUR={(4,3,"011"),(4,3,"012"),(4,3,"013"),(5,2,"012")}
SHA={
    "pairs":"db7271a303178aecd028a255381b7a2281669e132a39a40b0bacd29b041f5340",
    "third":"377390aede1681b6754d187dbd81ca00710c709b7ed6877ff06728c9b4f4d5ee",
    "fourth":"4b41c81938182ac9c750d3a7f56aaec3868ef62bccc7484307bbb96e86c58332",
}
def require(v):
    if not v:raise ArithmeticError("mismatch in verification")
def casecheck(data):
    rows={(d['order'],d['m'],d['b'])for d in data}
    expected={(3,r,b)for r,b in THREE if b!="022"}
    expected.update((4,r,b)for r,s,b in FOUR if b!="013")
    require(len(data)==len(rows)==9 and rows==expected)
def locate(name):
    entries=[v for v in (HERE/(name+".json"),HERE/(name+".json.gz")) if v.is_file()]
    require(len(entries)==1)
    return entries[0]
def load(name):
    path=locate(name)
    raw=path.read_bytes()
    if path.suffix==".gz":raw=gzip.decompress(raw)
    digest=hashlib.sha256(raw).hexdigest()
    require(digest==SHA[name])
    return json.loads(raw)
def verify():
    require(__debug__)
    passed={(r,s,''.join(map(str,b)))for r,s,b in screen.run()}
    require(passed==FOUR)
    data=load("pairs")
    casecheck(data)
    for d in data:pairs.check(d)
    for name,n,h in [('third',22206,385),('fourth',15719,83)]:
        d=load(name)
        require(len(d['rows'])==n and len(d['tests'])==h)
    r=third.check(locate("third"))
    s=fourth.check(locate("fourth"))
    require(sum(abs(x)for x in r.values())==18887742)
    require(sum(x*x for x in s.values())==2125572036592917380548)
    print("All 11 exclusions verified.",flush=True)
    return {3:r,4:s}
if __name__=="__main__":
    if sys.argv[1:] not in ([],["--direct"]):raise SystemExit("Expected only --direct")
    primary=verify()
    if sys.argv[1:]:
        sys.path.insert(0,str(HERE.parent/"audit"))
        import direct
        direct.compare(direct.independent(),primary)
