"""Generate the finite list of fixed comparisons from the exact integer headers."""
import argparse
from pathlib import Path
import grams
from grams import read_file as load, require

NAMES = [f"{k}{i:02}" for k,n in [("B",44),("T",9),("U",24)] for i in range(1,n+1)]

HEAD="""import CQC.ScaleTransfer

/-! Integer data for 44 bounded and 33 unrestricted first-coordinate
comparisons. Both coefficient matrices are given symmetrically.
The band centers and enlargement have denominator 100000000.
Every coefficient, including the skew correction, has denominator
10000000000000. The two sparsity proofs are kernel decisions. -/

noncomputable section
namespace CQC.Cover.Boxes.Fixed

abbrev Entries := Fin 7 → Fin 7 → ℤ

def decode (M : Entries) : Coeff := fun i j => (M i j:ℝ) / 10000000000000

def support (M : Entries) := ∀ i j, 2 < degU i + degU j → M i j = 0

theorem decode_sparse {M : Entries} (h : support M) : sparse (decode M) := by
  intro i j hij
  rw [decode,h i j hij,Int.cast_zero,zero_div]

"""

def tables(d):
    b=d['id'][0]=='B'
    v=iter(d['coefficients'])
    result=[]
    for pairs in grams.positions(b):
        m=[[0]*7 for _ in range(7)]
        for i,j in pairs:
            require(0<=i<=j<7,'position')
            m[i][j]=m[j][i]=next(v)
        require(len(set(pairs))==len(pairs),'duplicate')
        result.append(m)
    theta=0 if b else next(v)
    require(not list(v),'extra coefficients')
    x,z,e=d['bounds'] if b else (0,d['bounds'][0],0)
    return (*result,theta,x,z,e)


def array(m):
    return '![\n  '+',\n  '.join('!['+', '.join(map(str,r))+']' for r in m)+']'


def named(d):
    tag=d['id']
    require(tag in NAMES and d["common"]==10**13, "identifier or denominator")
    require(all(type(q) is int for q in [*d['coefficients'],*d['bounds']]), "integer entries")
    b=tag[0]=='B'
    n,f,theta,x,z,e=tables(d)
    cond='(Band x e)' if b else '(fun _ => True)'
    skew='0' if b else '(skewNumerator:ℝ) / 10000000000000'
    proofs='' if b else """
theorem nSparse : sparse N := decode_sparse (by unfold support;decide +kernel)
theorem dSparse : sparse D := decode_sparse (by unfold support;decide +kernel)
"""
    return f"""namespace {tag}

def nData : Entries := {array(n)}

def dData : Entries := {array(f)}

def N : Coeff := decode nData
def D : Coeff := decode dData
def skewNumerator : ℤ := {theta}
def θ : ℝ := {skew}
def x : ℝ := {x} / 100000000
def z : ℝ := {z} / 100000000
def e : ℝ := {e} / 100000000

def statement : Prop := Comparison N D θ {cond} (Band z e)
{proofs}
end {tag}

"""


def source(archives,names=NAMES):
    text=HEAD
    for n in names:
        d=load(archives/(n+'.gz'))
        require(d['id']==n,'file name')
        text+=named(d)
    return text+'end CQC.Cover.Boxes.Fixed\n'


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument("directory",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    args.output.write_text(source(args.directory))
