"""Independent verification for the finite set of interior-filter certificates.

Only standard-library imports. Instead of propagating remainder prices,
charge a necessary number of changes at the smallest available penalty.
The elementary half-interval gate inequality is an analytic input.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
CLAIM = ("Each of the fourteen listed filters has an optimal balanced direct split "
         "with ideal trial prescription 128459 under the stated rule.")


def must(ok, label):
    if not ok:
        raise ValueError(label)


def unique(seq):
    d = dict(seq)
    must(len(seq)==len(d),"duplicate field")
    return d


def read(file):
    return json.loads(file.read_text(encoding="utf-8"),object_pairs_hook=unique)


def run(m, moved):
    name = ("move-" if moved else "peak-")+str(m)
    doc,proof = [read(ROOT/"examples"/(name+ext)) for ext in (".json",".proof.json")]
    raw = json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    must(sha256(raw).hexdigest()==proof["input"],"input binding")
    a = F(3,4)
    roots = doc["types"]
    must(set(doc)=={"k","types"} and type(doc["k"]) is int and doc["k"]==2 and
         type(roots) is list and len(roots)==2*m+2, "size")
    must(all(type(z) is list and len(z)==3 and type(z[0]) in (int,str)
             and type(z[1]) in (int,str) and type(z[2]) is int for z in roots),"type")
    must(roots[:2]==[["-9/4",0,4*m],["9/4",0,4*m]],"exteriors")
    take = proof["take"]
    must(type(take) is list and len(take)==len(roots) and all(type(x) is int for x in take)
         and take[:2]==[2*m,2*m] and sum(take)==5*m,"sizes of slots")
    must(proof["points"]==["-3/4","3/4"] and proof["packets"]==[m,m,2*m]
         and proof["format"]=="probe-prices-1" and proof["base"]=="4"
         and type(proof["power"]) is int and proof["power"]==5 and
         proof["method"]==("remainders" if moved else "product"),"metadata")
    D = 10**6*m*m
    h = m//6
    p = (m+1)//2-h
    votes = [5,-5]
    score = 0
    changes,penalty,favorable,ratios = [],[],[],[]
    total = [F(0),F(0)]
    for j in range(1,m+1):
        b = 3 if j<=h else 1
        votes.extend([b,-b])
        U,V = roots[2*j:2*j+2]
        t = F(V[0])/a
        must(0<t<1 and F(U[0])==-a*t and F(U[1])==F(V[1])==a*a*(1-t*t)
             and U[2]==V[2]==1, "matched pair")
        r = (1+t)/(1-t)
        index = D*r
        must(index.denominator==1,"rational lattice")
        J = int(index)
        if not moved or j!=p+1:
            J += (j+1) if j<=p else -(j+1)
        must(J**5 < D**5*4**b < (J+1)**5,"reconstruct fifth-root floor")
        drift = r**5/4**b
        must(drift!=1,"unexpected equality")
        w = b if drift<1 else -b
        score += w
        changes.append((-w)%5)
        penalty.append(max(drift,1/drift))
        favorable.append(min(drift,1/drift))
        pick = take[2*j:2*j+2]
        must(pick in ([0,1],[1,0]),"one member per pair in witness")
        z = t if pick[0] else -t
        total[0] += 1/(2*(1+z))
        total[1] += 1/(2*(1-z))
        ratios.append((1+z)/(1-z))
    must(proof["scores"]==votes and all(type(w) is int for w in proof["scores"]),"weight list")
    # Reflection exchanges the two witnesses. Each gate mean controls
    # a half-interval of each row and multiplying bounds controls P.
    must(max(total)*6561 < m*4096,"continuous enclosure")
    # Every row has odd score and the two scores sum to zero. Orient
    # toward positive score. Its fifth power costs at least 4 times
    # the minimum possible drift, or at least 16 times at score >=2.
    # At score one a wrong remainder requires at least two toggles
    # if no single removal or insertion reaches one. All exterior
    # toggles have zero remainder and no cost. Every inner toggle
    # costs at least min(penalty).
    baseline = prod(favorable)
    if score%5==1:
        correction = F(1)
    else:
        must((1-score)%5 not in changes, "one change suffices")
        correction = min(penalty)**2
    lower5 = 4*baseline*min(4,correction)
    value = prod(ratios)
    must(value>1 and value**5==lower5,"lower bound does not meet the witness")
    return ceil(73780*value**2)


def verify(packet):
    must(packet["objective"]==(ROOT/"objective.md").read_text(encoding="utf-8"),"objective")
    reply = packet["response"]
    must(reply["claim"]==CLAIM,"claim")
    costs = [run(m,move) for m in (7,15,31,63,127,255,511) for move in (False,True)]
    must(reply["certificate"]==costs==[128459]*14,"reported trials")
    return {"status":"verified","verified_claim":CLAIM,
            "detail":"Reconstructed all input parameters. A bound by the cheapest changes "
                     "meets each witness. The gate inequality and ideal observation model are analytic inputs."}


if __name__ == "__main__":
    try:
        packet = ({"objective":(ROOT/"objective.md").read_text(encoding="utf-8"),
                   "response":read(ROOT/"answer.json")} if sys.argv[1:]==["--local"]
                  else json.load(sys.stdin,object_pairs_hook=unique))
        print(json.dumps(verify(packet)))
    except Exception as e:
        print(json.dumps({"status":"unresolved","detail":str(e)}))
        if sys.argv[1:]==["--local"]:
            raise
