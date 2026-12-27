"""The 77 final balanced sums and application of the analytic rules."""
from fractions import Fraction as F
import json
from coefficient_route import require
from rectcatalog import tables,array
from rectlibrary import PRE,OPEN,ROOT,name
from rectparts import coefficients
from rectscreen import MULT,routing,reduce_raw
from rectslots import unit,SLOTS
from localize import just_int


def scaled(data):
    n,f,theta,*_=tables(data)
    a,b=[q//10**6 for q in data['scales'][:2]]
    sizes=[10000*a,10000*b,100*a*a,100*b*b,100*a*b,a*a*b,a*b*b]
    def amount(x):
        return just_int(F(-data['den']*x,12*10**25))
    def table(x):
        return [[amount(sizes[i]*sizes[j]*x[i][j]) for j in range(7)] for i in range(7)]
    return table(n),table(f),amount(theta*a*a*b*b*10000)


def expected(data,library):
    all_terms=[]
    for p,c in coefficients(data).items():
        all_terms.extend((k,x*just_int(-MULT*c)) for k,x in library[name(p)])
    return [(k,v) for k,v in reduce_raw(all_terms) if v]


def slot_values(data,library):
    n,d,t=scaled(data)
    result=[]
    for which,i,j in SLOTS:
        m=(n[i][j] if which=='n' else d[i][j] if which=='d' else t)
        for p,weight in unit((which,i,j)):
            require(abs(weight*m)<2**135,"trace weight")
            result.extend((k,x*m*weight) for k,x in library[name(p)])
    require([(k,v) for k,v in reduce_raw(result) if v]==expected(data,library),
            "nonmatching scaled traces")
    return result


def proposal(dest,data,library):
    tag=data['id']
    positive=slot_values(data,library)
    neg=json.loads((dest/("screen"+tag+".json")).read_text())
    joined=positive+neg
    bad=[(k,v) for k,v in reduce_raw(joined) if v]
    require(not bad,('unbalanced final comparison',tag,len(bad),bad[:3]))
    route=routing(tuple(k for k,x in joined))
    n,d,k=scaled(data)
    x,y=[q//10**6 for q in data['scales'][:2]]
    p=data['den']
    form="Screen"+tag
    t="0" if tag[0]=="B" else "skewNumerator"
    src=f"""import CQC.RectMultipliers
import CQC.RectScreen{tag}

{PRE}namespace CQC.Cover.Boxes.Fixed.{tag}
{OPEN}
open {ROOT}

def np : Entries := {array(n)}

def dp : Entries := {array(d)}

def kp : ℤ := {k}

def amounts := Scheme.multipliers np dp kp

{route}

theorem nTest : Fits {x} {y} {p} nData (Scheme.nView np) := by
  unfold Fits
  decide +kernel

theorem dTest : Fits {x} {y} {p} dData (Scheme.dView dp) := by
  unfold Fits
  decide +kernel

theorem kTest : SkewFits {x} {y} {p} {t} kp := by
  unfold SkewFits
  decide +kernel

theorem amounts_ok : amounts.all (fun m => decide (|m| < 2^135)) = true := by decide +kernel

theorem balance_ok : plan.accepts ((rebuild Scheme.bank amounts).merge {form}.screen) = true := by
  decide +kernel

#print axioms nTest
#print axioms dTest
#print axioms kTest
#print axioms amounts_ok
#print axioms balance_ok
end CQC.Cover.Boxes.Fixed.{tag}
"""
    print(tag,'trace',len(positive),'remainder',len(neg),'balanced',len(joined),
          'largest amount in bits',max(abs(v).bit_length() for k,v in joined),flush=True)
    return src


def conclude(tag):
    if tag[0]=='B':
        begin=""
        result="certified_bounded (x := x) (z := z) (e := e)"
    else:
        begin="  unfold statement e\n  rw [zero_div]\n"
        result="certified_unbounded (z := z)"
    return f"""{PRE}namespace CQC.Cover.Boxes.Fixed.{tag}
{OPEN}
open {ROOT}

def traceInput := Scheme.select np dp kp

theorem sizes : smallMultipliers traceInput = true :=
  Scheme.amounts_read np dp kp amounts_ok

theorem balanced : plan.accepts ((bundle traceInput).merge Screen{tag}.screen) = true :=
  Scheme.price_read np dp kp plan Screen{tag}.screen balance_ok

theorem checked : statement := by
{begin}  exact {result}
    (by norm_num [cents]) (by norm_num [cents]) (by decide +kernel)
    nTest dTest kTest (Scheme.correct np dp kp) sizes (Scheme.total np dp kp)
    Screen{tag}.negative balanced

#print axioms sizes
#print axioms balanced
#print axioms checked
end CQC.Cover.Boxes.Fixed.{tag}
end
"""


def records(c,lo,hi):
    return tuple(f'{c}{i:02d}' for i in range(lo,hi+1))


def groups():
    # Keep one inexpensive single-case replay in each family.
    yield from ((t,(t,)) for t in ('B01','T01','U01'))
    for c,l,h in [('B',2,5),('B',6,10),('B',11,44),('T',2,9),('U',2,24)]:
        for i in range(l,h+1,6):
            tags=records(c,i,min(h,i+5))
            yield tags[0]+'To'+tags[-1],tags


def partition():
    result=dict(groups())
    labels=[t for tags in result.values() for t in tags]
    expected=records('B',1,44)+records('T',1,9)+records('U',1,24)
    require(len(labels)==77 and sorted(labels)==sorted(expected),'partition')
    return result


def generate(dest,group,proposals):
    tags=partition()[group]
    stages=[proposals[t] for t in tags]
    if len(stages)==1:
        raw=stages[0]
    else:
        heads=['import CQC.RectMultipliers']+[f'import CQC.RectScreen{t}' for t in tags]
        parts=[s[s.index('set_option'):]+'\nend\n' for s in stages]
        raw='\n'.join(heads)+'\n\n'+'\n'.join(parts)
    (dest/'CQC'/f'RectPrice{group}.lean').write_text(raw)
    imports=f'import CQC.RectReconstruct\nimport CQC.RectPrice{group}\n\n'
    proofs='\n'.join(conclude(t) for t in tags)
    (dest/'CQC'/f'RectComplete{group}.lean').write_text(imports+proofs)
