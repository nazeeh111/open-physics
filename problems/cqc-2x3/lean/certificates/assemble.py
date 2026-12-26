"""Compose the handoff identities of the seven matrices and the trace lists."""
from pathlib import Path
import argparse
import json
from coefficient_route import write_plan, collect_terms, require
from caprows import MOD,OPEN,PRE


def chain(xs, fn, infix):
    out=xs[0]
    for x in xs[1:]:
        out = f'({out}.{fn} {x})' if infix else f'({fn} {out} {x})'
    return out


def suffix(code,serial):
    return f'{code}Block{serial}'


def compose(dest,tag):
    m=[suffix(tag,b) for b in range(7)]
    cs=[f'Cancel{tag}{s}' for s in ('U','V')]
    base=[f'CheckTerms{d}' for d in range(8)]
    extra=['CheckShiftTerms'] if tag=='H00' else base
    routeA=base+extra
    routeB=m+cs
    seq=routeA+routeB
    values=[]
    for dep in seq:
        values.extend(json.loads((dest/(dep+'.json')).read_bytes()))
    require(not collect_terms(values),'nonzero endpoint')
    ctrl=write_plan('finish',values)
    lhs=chain([name+'.summary' for name in base],'merge',True)
    hl=chain([name+'.equality' for name in base],'Recorded.join',False)
    rhs=chain([name+'.summary' for name in routeB],'merge',True)
    hb=chain(['('+name+'.signed capUnits)' for name in m[:4]] +
             [name+'.signed' for name in routeB[4:]], 'Nonpositive.merge',False)
    imports='\n'.join('import CQC.'+name for name in dict.fromkeys(
        ['Sort'+x for x in m]+cs+routeA))
    if tag=='H00':
        comp='captured.merge CheckShiftTerms.summary'
        cname='Ledger.total'
        hc='recorded_core.join CheckShiftTerms.equality'
        factor='Ledger.multiple_pos'
        rc='Ledger.total_cost'
        price='(1/20)'
    else:
        comp='captured.merge captured'
        cname='(Ledger.core ++ Ledger.core)'
        hc='recorded_core.join recorded_core'
        factor='(mul_pos (by norm_num) Ledger.multiple_pos)'
        rc='Ledger.twice_cost'
        price='0'
    src=f"""{imports}

{PRE}namespace {MOD}.Final{tag}
{OPEN}

def captured := {lhs}
def matrixPart := {rhs}
def tracePart := {comp}

theorem recorded_core : Recorded Ledger.core captured :=
  {hl}

theorem recorded_trace : Recorded {cname} tracePart :=
  {hc}

theorem nonpositive : Nonpositive capUnits matrixPart :=
  {hb}

{ctrl}

theorem cancellation : finish.accepts (tracePart.merge matrixPart) = true := by
  decide +kernel

theorem polynomial_test : Test {price} :=
  settle {factor} {rc} recorded_trace nonpositive cancellation

theorem endpoint : CQC.Cover.Physical.Bloch.endpoint {price} :=
  polynomial_test.endpoint

#print axioms cancellation
#print axioms polynomial_test
#print axioms endpoint

end {MOD}.Final{tag}
"""
    path=dest/'CQC'/f'Final{tag}.lean'
    path.write_text(src)
    print(tag,len(values),path.stat().st_size,flush=True)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path)
    args=p.parse_args()
    for code in ('H00','H01'):
        compose(args.output,code)


if __name__=='__main__':
    main()
