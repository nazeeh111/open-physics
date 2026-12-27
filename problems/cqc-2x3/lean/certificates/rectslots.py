"""All thirty independent entries of the two feature matrices and skew term."""
import argparse
import json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import grams
from rectparts import layout
from rectlibrary import ROOT, OPEN, PRE, name
from rectcatalog import array
from localize import just_int
from coefficient_route import require

N,D=grams.positions(True)
SLOTS=[('n',i,j) for i,j in N]+[('d',i,j) for i,j in D]+[('s',0,0)]
MAP=layout(True)+[{('TVV',True):F(1),('VTV',True):F(-1)}]
LIBRARY=ROOT+'.Library'
SCOPE=ROOT+'.Scheme'


def label(t):
    return t[0]+str(t[1])+str(t[2])


def at(t):
    s,i,j=t
    return f"({s} {i} {j})" if s!='s' else s


def cost(t):
    s,i,j=t
    if s=='s':return 'ent w [U,U] * Square.skewTerm w V'
    fn='Square.symmetric' if s=='n' else 'Square.simpson'
    pos=f"{fn} w (components {i}) (components {j})"
    neg=f"{fn} w (components {j}) (components {i})"
    v=pos if i==j else f'({pos} + {neg})'
    return v if s=='n' else f'-({v})'


def amount(s):
    part=cost(s)
    return f"192*ent w [T,T]*({part})"


def view(s,pairs):
    m=[['0']*7 for i in range(7)]
    for i,j in pairs:m[i][j]=m[j][i]=f"{s} {i} {j}"
    return f"def {s}View ({s} : Fixed.Entries) : Fixed.Entries := "+array(m)


def unit(t):
    parts=[(p,just_int(96*v)) for p,v in MAP[SLOTS.index(t)].items()]
    require(all(m and abs(m)<=192 for p,m in parts),t)
    return parts


def pair_sum(s):
    terms=[f'({at(t)}:ℂ) * ({cost(t)})' for t in SLOTS if t[0]==s]
    h='arithmetic' if s=='n' else 'priced'
    lhs='' if s=='n' else '-'
    return f"""theorem decompose_{s} (w : Coeffs) ({s} : Fixed.Entries) :
    {lhs}{h} w (whole ({s}View {s})) =
      """+' +\n      '.join(terms)+f""" := by
  simp [{h},whole,{s}View,Fin.sum_univ_seven]
  ring

#print axioms decompose_{s}
"""


def views():
    return f"""import CQC.WeylCatalogProof

{PRE}namespace {SCOPE}
{OPEN}
open CQC.Cover.Boxes

{view("n",N)}

{view("d",D)}

{pair_sum("n")}

{pair_sum("d")}

end {SCOPE}
"""


def expanded(t,parts):
    """Prove the long entry as a polynomial in a completely arbitrary
    word functional. The final application is by definitional equality.
    """
    def word(w):
        return 'F ['+','.join(w)+']'
    def ent(w):
        return '('+word(w)+'/2)'
    def paired(x,y):
        a,b = ent('TT'+x+y),ent('TT'+y+x)
        c,d = ent('T'+x+'T'+y),ent('T'+y+'T'+x)
        return '(('+a+'+'+b+'+2*('+c+'+'+d+'))/6)'
    def scaled(a,b):
        return '((((1/2:ℝ):ℂ))*('+a+'+'+b+'))'
    def jordan(h):
        if j==4:return scaled(h('UV'),h('VU'))
        return scaled(scaled(h('VUV'),h('VVU')),scaled(h('UVV'),h('VUV')))
    s,i,j=t
    require(s=='d' and (i,j) in ((2,4),(3,4),(0,6),(1,6)),t)
    atom=('U','V','UU','VV')[i]
    lhs=[]
    for (letters,extra),mult in parts:
        require(not extra,t)
        lhs.append('(((m*('+str(mult)+'):ℤ):ℂ)*'+word('T'+letters)+'*('+ent('TT')+'*1))')
    require(all(x.count('(')==x.count(')') for x in lhs), 'row delimiters')
    left=' +\n        ('.join(lhs)+' + 0'+')'*(len(lhs)-1)
    right=jordan(lambda z:paired(atom,z))+' +\n        '+jordan(lambda z:paired(z,atom))
    return f"""  have identity (F : List Letter → ℂ) :
        {left} =
        (m:ℂ) * (192 * {ent('TT')} * (-({right}))) := by
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  exact identity w.value"""


def individual(t):
    tag=label(t)
    parts=unit(t)
    terms='[\n  '+',\n  '.join(f'({name(p)}.term,m*({k}))' for p,k in parts)+']'
    good='⟨'+', '.join(name(p)+'.valid' for p,k in parts)+', trivial⟩'
    unfold=','.join(name(p)+'.term' for p,k in parts)
    core=['x0','z0','x0.times x0','z0.times z0','mix','x0.jordan mix','z0.jordan mix']
    reduce='' if t[0]=='s' else '  simp only ['+', '.join(f'show components {j} = {core[j]} from rfl' for j in sorted(set(t[1:])))+']\n'
    proof=expanded(t,parts) if t[0]=='d' and t[1:] in ((2,4),(3,4),(0,6),(1,6)) else f"""{reduce}  simp only [{tag},rows,Square.total,TraceRow.cost,aux,Pattern.row,{unfold},
    Square.symmetric,Square.simpson,reading,Expr.two,Expr.distribute,Expr.jordan,
    Square.paired,Square.skewTerm,direct,through,ent,x0,z0,mix,Square.first,Square.second,
    List.cons_append,List.nil_append,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring"""
    return f"""
def {tag} (m : ℤ) : InstanceList := {terms}

theorem good_{tag} (m : ℤ) : good ({tag} m) :=
  {good}

theorem eval_{tag} (m : ℤ) (w : Coeffs) :
    Square.total (rows ({tag} m)) w = (m:ℂ) * ({amount(t)}) := by
{proof}

#print axioms eval_{tag}
"""


def block(group):
    imports='\n'.join(f'import CQC.RectLibrary{i}' for i in range(10))
    return f"""{imports}
import CQC.RectSlotView

{PRE}namespace {SCOPE}
{OPEN}
open {LIBRARY}

"""+"\n".join(individual(t) for t in group)+f"\nend {SCOPE}\n"


def block_value(kind,slots):
    tag=kind+'Block'
    var='s' if kind=='s' else kind
    ty='ℤ' if kind=='s' else 'Fixed.Entries'
    out=f"private def {tag} ({var} : {ty}) : Calculation :=\n"
    for i,t in enumerate(slots):
        n=label(t)
        m=at(t)
        out+=f"  let v{i} := singleContribution ({n} {m}) {m}\n"
        out+=f"    (fun w => {cost(t)}) (good_{n} {m}) (eval_{n} {m})\n"
    expression="v0"
    for i in range(1,len(slots)):
        expression=f"(combineContributions {expression} v{i})"
    return out+"  "+expression+"\n"


def aggregate():
    imports='\n'.join(f'import CQC.RectSlotPart{i}' for i in range(5))
    parts='\n'.join(block_value(kind,[t for t in SLOTS if t[0]==kind]) for kind in 'nds')
    return f"""{imports}

{PRE}namespace {SCOPE}
{OPEN}
open CQC.Cover.Boxes

/- Keep the list, its value and both proofs together. Append and
addition then need to be reconciled only for abstract lists. -/
private structure Calculation where
  inputs : InstanceList
  value : Coeffs → ℂ
  valid : good inputs
  accounting (w : Coeffs) :
    Square.total (rows inputs) w = 192 * ent w [T,T] * value w

private def singleContribution (z : InstanceList) (m : ℤ) (a : Coeffs → ℂ)
    (g : good z)
    (h : ∀ w, Square.total (rows z) w = (m:ℂ) * (192 * ent w [T,T] * a w)) :
    Calculation where
  inputs := z
  value := fun w => (m:ℂ) * a w
  valid := g
  accounting w := (h w).trans (mul_left_comm (m:ℂ) (192 * ent w [T,T]) (a w))

private def combineContributions (p q : Calculation) : Calculation where
  inputs := p.inputs ++ q.inputs
  value := fun w => p.value w + q.value w
  valid := good_append p.valid q.valid
  accounting w := by
    rw [rows_append,Square.total_append,p.accounting,q.accounting,mul_add]

{parts}
private def calculation (n d : Fixed.Entries) (s : ℤ) : Calculation :=
  combineContributions (combineContributions (nBlock n) (dBlock d)) (sBlock s)

def select (n d : Fixed.Entries) (s : ℤ) : InstanceList :=
  (calculation n d s).inputs

theorem correct (n d : Fixed.Entries) (s : ℤ) : good (select n d s) :=
  (calculation n d s).valid

theorem total (n d : Fixed.Entries) (s : ℤ) (w : Coeffs) :
    Square.total (rows (select n d s)) w =
    192 * main w (whole (nView n)) (whole (dView d)) s := by
  have hn : arithmetic w (whole (nView n)) = (nBlock n).value w := decompose_n w n
  have hd : -priced w (whole (dView d)) = (dBlock d).value w := decompose_d w d
  have h : 192 * main w (whole (nView n)) (whole (dView d)) s =
      192 * ent w [T,T] * ((nBlock n).value w + (dBlock d).value w +
        (s:ℂ)*(ent w [U,U] * Square.skewTerm w V)) := by
    rw [main,sub_eq_add_neg,hn,hd,Complex.ofReal_intCast,
        mul_assoc (s:ℂ) (ent w [U,U]), mul_assoc (192:ℂ) (ent w [T,T])]
  exact ((calculation n d s).accounting w).trans h.symm

#print axioms correct
#print axioms total

end {SCOPE}
"""


def generate(dest):
    files={'RectSlotView':views(),'RectSlotSum':aggregate()}
    for i in range(5):
        files['RectSlotPart'+str(i)]=block(SLOTS[i::5])
    for n,s in files.items():
        (dest/"CQC"/(n+'.lean')).write_text(s)
        print(n,len(s),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument("dest",type=Path)
    generate(p.parse_args().dest)
