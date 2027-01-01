"""Independent heat benchmark replay by a signed sum per reciprocal pair."""
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, prod
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
CLAIM = ("The four reciprocal heat inventories have optimal direct trial prescriptions "
         "86589, 86589, 86586 and 86577 at 7, 15, 31 and 63 pairs under the stated rule.")


def check(ok, item):
    if not ok:
        raise ValueError(item)


def unique(entries):
    data = dict(entries)
    check(len(entries) == len(data), "duplicate key")
    return data


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def minimum(m, doc, proof):
    check(m in (7,15,31,63), "pair count")
    check(type(doc) is dict and set(doc) == {"k","types"} and
          type(doc["k"]) is int and doc["k"] == 2 and type(doc["types"]) is list and
          len(doc["types"]) == 2*m, "inventory size")
    digest = sha256(json.dumps(doc, sort_keys=True, separators=(",",":")).encode()).hexdigest()
    check(proof["input"] == digest, "binding")
    take = proof["take"]
    check(len(take) == 2*m and all(type(i) is int and i in (0,1) for i in take)
          and sum(take) == m, "balanced assignment")
    states = {0:1}
    denominator = 1
    chosen = Q(1)
    drift = Q(1)
    radix = Q(13,12)
    for j in range(m):
        shift = 2*((3*j+2) % 7)+1
        p = 2**24+j+1
        q = 2**24
        tilt = radix**shift * Q(p,q)
        drift *= Q(p,q)
        for pos in (2*j, 2*j+1):
            a, h, t = doc["types"][pos]
            check(type(a) in (int, str) and type(h) in (int, str) and type(t) is int and t == 1,
                  "column")
            a, h = Q(a), Q(h)
            check(h == 1-a*a and abs(a) < Q(1,2), "endpoint and heat hypotheses")
            actual = ((1-a)**2+h)/((1+a)**2+h)
            check(actual == (tilt if pos==2*j else 1/tilt), "pair or spectrum")
            if take[pos]:
                chosen *= actual
        # Induction on the signed exponent. Pick either singleton,
        # or contribute zero (double or omit). Each step has denominator p*q.
        after = {}
        for w, u in states.items():
            for d, v in ((-shift,u*q*q), (0,u*p*q), (shift,u*p*p)):
                key = w+d
                if key not in after or after[key] > v:
                    after[key] = v
        denominator *= p*q
        states = after
    # m odd forces a nonzero odd exponent. Complementation permits
    # positive exponent. Drift < radix keeps the associated ratio above 1.
    check(drift < radix, "perturbation bound")
    # Any odd exponent has an odd number of singleton pairs.
    # Assign half the remaining pairs twice and omit the other half.
    optimum = min(radix**w * Q(num,denominator) for w, num in states.items()
                  if w > 0 and w % 2 == 1)
    check(optimum > 1 and optimum == max(chosen,1/chosen), "not an optimal assignment")
    return ceil(73780*optimum**2)


def verify(packet):
    check(packet["objective"] == (ROOT/"objective.md").read_text(encoding="utf-8"), "objective")
    response = packet["response"]
    check(response["claim"] == CLAIM, "claim")
    values = [minimum(m, *(load(ROOT/"study"/f"pair-{m}{extra}.json")
                          for extra in ("",".proof"))) for m in (7,15,31,63)]
    check(response["certificate"] == values == [86589,86589,86586,86577], "counts")
    return {"status":"verified", "verified_claim":CLAIM,
            "detail":"Verified the prescribed roots and optimal rows with a signed three-choice recurrence. The endpoint inequality and trial interpretation are analytic inputs."}


if __name__ == "__main__":
    try:
        packet = ({"objective":(ROOT/"objective.md").read_text(encoding="utf-8"),
                   "response": load(ROOT/"answer.json")} if sys.argv[1:]==["--local"]
                  else json.load(sys.stdin, object_pairs_hook=unique))
        print(json.dumps(verify(packet)))
    except Exception as e:
        print(json.dumps({"status":"unresolved","detail":str(e)}))
        if sys.argv[1:]==["--local"]:
            raise
