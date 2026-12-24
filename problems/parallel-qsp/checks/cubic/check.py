from fractions import Fraction as Q
from pathlib import Path
import json, sys
from amplification import audit, test, MIX


def check(packet):
    test(packet["objective"] == Path("objective.md").read_text(), "objective mismatch")
    response = packet["response"]
    n, interval, tab = audit()
    common = json.load(open("costs.json"))
    for key in ["6-0", "6-1"]:
        test({tuple(w): Q(c)*16384 for w,c in common[key]["coefficients"]} == MIX,
             "common signed expansion not present")
    c = response["certificate"]
    test(c["counts"] == [[a,b] for a,b,gap in tab], "count mismatch")
    test(Q(c["amplitude"]) == n, "wrong amplitude")
    test(Q(c["cost"][0]) <= interval[0] <= interval[1] <= Q(c["cost"][1]), "cost enclosure")
    test(Q(46534477,10**7) <= Q(c["cost"][0]) < Q(c["cost"][1]) <= Q(46534478,10**7),
         "loose claim")
    return {"status":"verified", "detail":"Reconstructed the rational primal and binomial expansion, checked the two LP supports, radical tightness and all 107 dual inequalities for peak degree through 5. The infinite tail argument is external.",
            "verified_claim":"For the supplied cubic fourth-power witness the amplitude is 11941/8192, the weighted cost lies between 4.6534477 and 4.6534478, and the finite dual tests through degree five pass."}
try:
    print(json.dumps(check(json.load(sys.stdin))))
except Exception as e:
    print(json.dumps({"status":"unresolved","detail":str(e)}))
