"""Failure controls and a small positive test for the archived checker."""
from pathlib import Path
from copy import deepcopy
import tempfile
import sys
import subprocess
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import encode, build, HERE
from grams import require, read_file, verify
from domain import sweep, secant


def rejected(f, why):
    try:
        f()
    except (ValueError, ArithmeticError):
        return
    raise ValueError(f"accepted invalid input: {why}")


def controls(exe, heads):
    # The zero center does not extend to an entire quadrant.
    require(not secant(0,80_000_000), "axis")
    require(not secant(60_000_000,60_000_000) and secant(66_000_000,66_000_000),
            "repeated secant argument")
    require(secant(20_133_000,95_000_000) and not secant(20_132_000,95_000_000),
            "strict secant controls")
    b = [(0,25_000_000,20_000_000,25_000_000)]
    require(len(sweep(b,20_000_000,25_000_000))==1,"positive cover")
    rejected(lambda:sweep([],20_000_000,25_000_000),"empty cover")
    rejected(lambda:sweep([(1,*b[0][1:])],20_000_000,25_000_000),"one unit missing")
    rejected(lambda:sweep([(0,25_000_000,20_000_001,25_000_000)],20_000_000,25_000_000),
             "vertical hole")

    obj = read_file(HERE/"grams"/"U01.gz")
    wrong = deepcopy(obj)
    wrong["coefficients"][0] += 1
    rejected(lambda:verify(wrong),"one-unit coordinate error")
    wrong = deepcopy(obj)
    wrong["forms"][0][1][0][0] = -1
    rejected(lambda:verify(wrong),"negative pivot")

    def run(text, ok):
        result = subprocess.run([str(exe)],input=text,text=True,capture_output=True)
        if ok:
            require(result.returncode==0 and len(result.stdout.splitlines())==1, "positive replay")
        else:
            require(result.returncode==1, "invalid stream did not fail cleanly")

    run("",False)
    for group in ("B01","U01","T01"):
        data = read_file(HERE/"tiles"/(group+".gz"))
        data["rectangles"] = data["rectangles"][:1]
        text, _, _ = encode(heads,data,group)
        run(text,True)
        run(text+"extraneous\n",False)
        run(text.rsplit(" ",1)[0],False)
        r = data["rectangles"][0][1][0]
        if group[0]=="B":
            r[0] = -1
        else:
            r[:3] = [1,-2,1]
        run(encode(heads,data,group)[0],False)
    print("Negative controls and all three positive examples passed.",flush=True)


if __name__=="__main__":
    from grams import catalogue
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)/"intervals"
        build(p)
        controls(p,catalogue())
