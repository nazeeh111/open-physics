"""Test rational mesh records, malformed records and endpoint response bias."""
from copy import deepcopy
from fractions import Fraction as F
import json
import re
from pathlib import Path
import mesh

HERE = Path(__file__).resolve().parent


def calibration():
    # P0=((x-1/3)^2(x+3/5))^m, m even. The norm is reached at both ends.
    def base(x):
        return (x-F(1,3))**2*(x+F(3,5))
    assert abs(base(1)) == abs(base(-1)) == F(32,45)
    assert abs(base(-F(13,45))) < F(32,45)
    assert base(F(1,3)) == 0
    inputs = json.loads((HERE/"twopeaks.json").read_text())
    cert = json.loads((HERE/"twopeaks.mesh.json").read_text())
    assert cert == mesh.make(inputs)
    n, k, n2 = mesh.verify(inputs, cert)
    assert inputs["projections"] == [["1/3", 2*(n//3)], ["-3/5", n//3]]
    assert n%6 == 0 and cert["copies_per_center"]%2 == 0
    # A lower bound on the sup error between the two normalized responses.
    ratio = F(1)
    for a, b in cert["added_locations"]:
        x, y = F(a), F(b)
        ratio *= ((1-x)**2+y*y)/((1+x)**2+y*y)
    ratio **= cert["copies_per_center"]
    assert 2**390 < ratio < 2**391
    print("two peaks", n, k, n2, "endpoint ratio in (2^390, 2^391)")
    print("normalized squared response bias exceeds 1-2^(-390)")
    article = HERE.parent
    if article.name == "anc":
        article = article.parent
    picture = (article/"case-figure.tex").read_text()
    coords = re.search(r"\\foreach \\x in \{([0-9.,\s]+)\}", picture)
    assert coords
    projected = [F(t.strip()) for t in coords[1].split(",")]
    locations = [F(a) for a, _ in cert["added_locations"]]
    assert len(projected) == len(locations) == 54
    for drawn, real in zip(projected, locations):
        assert abs(drawn-F(13,2)*(1+real)) <= F(1,200000000)
    print("verified all 54 figure positions")
    mutations = [
        lambda t: t.update(degree_after=t["degree_after"]+1),
        lambda t: t.update(copies_per_center=2),
        lambda t: t["added_locations"].pop(),
        lambda t: t["added_locations"].reverse(),
        lambda t: t["added_locations"][3].__setitem__(0,"0"),
        lambda t: t["added_locations"][0].__setitem__(1,"-1"),
        lambda t: t.update(unknown=4),
    ]
    for modify in mutations:
        damaged = deepcopy(cert)
        modify(damaged)
        try:
            mesh.verify(inputs, damaged)
        except (ValueError, ArithmeticError):
            continue
        raise AssertionError("invalid record passed")
    print("rejected",len(mutations),"altered records")


def angular():
    tests=0
    for n in (64,4096,1048576):
        for den in (n, int(n**.5)):
            data={"projections":[["-11/10",1], ["-1/3",1], [0,1],
                                 ["7/17",1], ["1",n-4]],
                  "h":f"1/{den}"}
            cert=mesh.make(data)
            n0, count, n1=mesh.verify(data,cert)
            print("angular",n0,den,count,n1)
            tests+=1
    assert tests==6


if __name__=="__main__":
    calibration()
    angular()
