"""Reconstruct the outward-rounded constants from small local Hamiltonians."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import argparse
import json
import os
import subprocess

from quantum_ruler import geometry as geo
from quantum_ruler.matching import _ln_interval
from quantum_ruler.windows import small_constants, ring_lower, Graph, prove_zero_sector
from quantum_ruler.trial import check_trial
from quantum_ruler.plane import tile_energy
from tools.pressure import pressure

ROOT = Path(__file__).resolve().parents[1]
RATIOS = geo.LEFT, geo.RIGHT


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def compile_tool(name, out):
    out.mkdir(exist_ok=True, parents=True)
    prog = out/name
    subprocess.run([os.environ.get("CXX","c++"), "-std=c++17","-Wall","-Wextra",
                    "-O3",str(ROOT/"tools"/(name+".cpp")),"-o",str(prog)], check=True)
    return prog


def square_jobs():
    for i in range(65):
        x = Q(i,128)
        colors = [1,-1,1,-1]
        g = Graph(colors,[(j,(j+1)%4,Q(1,4)) for j in range(4)],
                  [s*x/2 for s in colors])
        yield (f'square-{i}',g,x*x-Q(1,4*128**2),1e-7)


def simple(out):
    cert = geo.constants()
    check(sum(Q('0.693148')**j/factorial(j) for j in range(18)) > 2,"log 2")
    check(2*_ln_interval(Q(2))[0]/5+_ln_interval(Q(5,4))[0] > Q('.5004'),
          "warm trial entropy")
    for name, caps in cert['trials'].items():
        leg, rung = check_trial(geo.DATA/(name+'.json'))
        print(f"{name} trial",float(leg),float(rung),flush=True)
        check(leg <= Q(caps[0]) and rung <= Q(caps[1]),"trial failed")
    a,b = check_trial(geo.DATA/'field.json')
    print("field trial",float(a),float(b),flush=True)
    check(all(t<=Q(c) for t,c in zip((a,b),cert['field_trial'],strict=True)),"field trial")
    check(tile_energy() <= Q(cert['plane']['trial']),"square trial")
    kernel = compile_tool("positive",out)
    for r in RATIOS:
        actual = small_constants(kernel,r)
        want = geo.at(r)
        for name, val in actual.items():
            print("lower",r,name,float(val),flush=True)
            check(val >= getattr(want,name),name+" comparison failed")
        check(want.run_cost <= -r/8-Q(1,4)-r*r/16-want.bulk, "one-rung comparison")
    curve = min(prove_zero_sector(kernel,square_jobs()).values())
    check(curve >= Q(cert["plane"]["curve"]),"curve comparison")
    print("curve",float(curve),flush=True)
    for record in [cert['pressure'],cert['plane']['pressure']]:
        lows = record['0'] if isinstance(record['0'],list) else [record['0']]
        check(all(Q(b) >= Q('.693148') for b in lows),"zero inverse temperature")
    print("PASS trial states, one-rung, chain, surface and curve bounds",flush=True)


def periodic(out):
    cert = geo.constants()
    ring = compile_tool("ring",out)
    q, aux = map(Q, cert['strong_rung'])
    r,weak = map(Q, cert['weak_rung'])
    curves = [*RATIOS,q,r,Q(4,7)]
    lower = ring_lower(ring,16,curves,True)
    check(all(v >= lim for v,lim in zip(lower,[geo.at(r).bulk for r in RATIOS]+[aux,weak,geo.refined_at(Q(4,7)).bulk],
                                        strict=True)), "periodic bound failed")
    print("PASS 32-spin bulk and auxiliary-rung comparisons including 4/7",flush=True)


def thermodynamic():
    cert = geo.constants()
    for square, ratios in [(True,[Q(1)]),(False,RATIOS)]:
        section = cert['plane'] if square else cert
        table = section['pressure']
        keys = [k for k in table if Q(k)>0]
        for i,r in enumerate(ratios):
            lower = Q(section['bulk']) if square else None
            values = pressure(8,r,list(map(Q,keys)),verbose=True,square=square,ground=lower)
            for k, v in zip(keys,values,strict=True):
                cap = Q(table[k] if square else table[k][i])
                print("log Z per spin", r, k, float(v), "<=", float(cap),flush=True)
                check(v<=cap, "partition comparison failed")
    print("PASS finite-temperature pressure and square bulk bounds",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part",choices=("simple","periodic","thermal","triangle","twists","bridges","ranges","heat","entropy","chain","lattice","isotopes","all"),default="all",nargs="?")
    parser.add_argument("--build",type=Path,default=ROOT/"build")
    args = parser.parse_args()
    if args.part in ("all","simple"):
        simple(args.build)
    if args.part in ("all","triangle"):
        from tools.triangular import verify_triangles
        verify_triangles()
    if args.part in ("all","twists"):
        from tools.twists import verify_twists
        verify_twists()
    if args.part in ("all","bridges"):
        from tools.bridge_bounds import verify
        verify()
    if args.part in ("all","entropy"):
        from tools.entropy_bounds import verify as verify_entropy
        verify_entropy()
    if args.part in ("all","chain"):
        from tools.chain_bounds import verify as verify_chain
        verify_chain()
    if args.part in ("all","heat"):
        from tools.heat_bounds import verify as verify_heat
        verify_heat()
    if args.part in ("all","ranges"):
        from tools.transfer import verify as verify_ranges
        verify_ranges()
    if args.part in ("all","lattice"):
        from quantum_ruler.lattice import reconstruct
        exact=reconstruct()
        check(json.dumps(exact,sort_keys=True)==json.dumps(
            json.loads((geo.DATA/"embedding.json").read_text()),sort_keys=True),"geometry proof mismatch")
        print("PASS measured diamond couplings, witness placements and plane threshold",flush=True)
    if args.part in ("all","isotopes"):
        from tools.isotopes import verify as verify_isotopes
        verify_isotopes()
        from tools.withheld import verify as verify_predictions
        verify_predictions()
    if args.part in ("all","periodic"):
        periodic(args.build)
    if args.part in ("all","thermal"):
        thermodynamic()


if __name__ == "__main__":
    main()
