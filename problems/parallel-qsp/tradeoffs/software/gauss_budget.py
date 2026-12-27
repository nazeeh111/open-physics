"""Exact sufficient-query comparison under the scalar calibration rule."""
import argparse
from fractions import Fraction as Q
from math import ceil, factorial
from pathlib import Path

from check import insist, load, evaluate, enclosure, plus
from poly import norm, save
from report import decimal, shots
from walk_check import compare


# A quadratic in t = x^2. The decimal values here are exact rationals.
C = list(map(Q,[".9967788394775","-.9369142553105",".3112360175269"]))
POLY = [C[0],0,C[1],0,C[2]]
A = C[0]
Y = [c/A for c in POLY]
BUDGET = Q(1,40)
LOW = Q(".00322116")
TAIL = Q(1,factorial(19))
TAYLOR = [Q((-1)**j,factorial(j)) for j in range(19)]
ERR = plus([c for v in TAYLOR for c in (v,0)][:-1],[-v for v in POLY])


def lower():
    # (2^5)*(5/4)=40. Positive terms for log 2 and log(5/4)
    # suffice for the lower bound. For the upper, use geometric tails.
    def log(z):
        x = sum(Q(2,(2*i+1)*z**(2*i+1)) for i in range(12))
        return x,x+Q(3,z**25)
    low,high = [5*a+b for a,b in zip(log(3),log(9))]
    insist(Q("3.68887") < low <= high < Q("3.689"), "logarithm")
    # A linear polynomial in t has zero second difference.
    chord = TAYLOR[0]+sum(TAYLOR)-2*evaluate(TAYLOR,Q(1,2))
    insist(chord-4*TAIL > 4*BUDGET, "degree three")
    for i,x in enumerate(map(Q,[0,".23463",".73424",1])):
        e = evaluate(TAYLOR,x)-evaluate(C,x)
        insist((-1)**i*e-TAIL > LOW, "alternating signs")
    n = ceil(2*low*((1-LOW)/(BUDGET-LOW))**2)
    insist(n==15455 and 6*ceil(2*low/BUDGET**2)>4*n,"integer comparison")
    return 4*n


def upper(result):
    insist(C[1]<-2*C[2]<0 and C[1]**2<4*A*C[2],"positivity and peak")
    upper = enclosure(ERR,result["witness"])[1]+TAIL
    code = result["gate"]
    err = A*compare(Y,code,4)
    cost = len(code["rays"])
    m = shots(A,upper+err)
    insist(m==15455 and cost==4, "walk bound")
    insist(upper<Q(".003221160526") and err<Q(1,10**12),"printed bias bounds")
    return dict(calls=cost,shots=m,queries=m*cost,model_bias=decimal(upper,15),
                circuit_bias=decimal(err,16))


def generate(path):
    from walk import synthesize
    data = dict(witness=norm(ERR,bits=30)[2:],gate=synthesize(Y))
    upper(data)
    save(path,data)


def run(path):
    target = lower()
    results = upper(load(path))
    insist(results["queries"]==target,"work comparison")
    print("Sharp ideal scalar budget",results)
    from negative import reject
    data = load(path)
    broken = dict(data,gate=dict(start=[0,1],rays=[]))
    reject(lambda:upper(broken),"walk bound")
    reject(lambda:upper(dict(data,witness=[0,"1"])),"missing child proof")
    from copy import deepcopy
    moved=deepcopy(data)
    moved["gate"]["rays"][0][0]+=10000
    reject(lambda:upper(moved),"printed bias bounds")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--file",type=Path,default=Path(__file__).resolve().parents[1]/"counts"/"budget.json")
    p.add_argument("--generate",action="store_true")
    options = p.parse_args()
    if options.generate:
        insist(not options.file.exists(),"use fresh output")
        generate(options.file)
    run(options.file)
