"""Trace and centering parts of the two fixed cap comparisons."""
import argparse
from pathlib import Path
from fractions import Fraction as F
import sys,json
from coefficient_route import collect_terms, write_series, write_plan, require
from ordinary import word
from localize import MULT, base_word, trace_terms, center_terms

PRE='''set_option maxHeartbeats 60000000
set_option maxRecDepth 34000
noncomputable section
'''
MOD='CQC.Cover.Weyl'
OPEN='open CQC.Cover.Packed CQC.Cover.Weyl.Letter'


def save(dest, name, content, summary=None):
    path=dest/'CQC'/(name+'.lean')
    path.write_text(content)
    if summary is not None:
        (dest/(name+'.json')).write_text(json.dumps(summary))
    print(name, path.stat().st_size,len(summary or []),flush=True)


def center(grams,dest,code):
    data=grams.read_file(grams.HERE/'endpoints'/(code+'.gz'))
    for xx,(base,tag) in enumerate(zip(center_terms(grams,data),('U','V'))):
        name=f'Cancel{code}{tag}'
        ys=list(base_word(grams,'T'+tag))
        prod=[(k+c,-v*x) for k,v,_ in base for c,x in ys]
        res=collect_terms(prod)
        sh=write_series('summary',res)
        pl=write_plan('plan',prod+res)
        z='[\n  '+',\n  '.join(f'({word(t)}, {-v})' for _,v,t in base)+']'
        content=f"""import CQC.WeylRecords

{PRE}namespace {MOD}.{name}
{OPEN}

def entries : MultisetTerms := {z}

{sh}
{pl}

theorem passed : zeroCheck entries {tag} summary plan = true := by decide +kernel

theorem signed : Nonpositive capUnits summary :=
  center_rule (b := {tag}) (by decide) passed

#print axioms passed
#print axioms signed

end {MOD}.{name}
"""
        save(dest,name,content,res)


def rows_literal(rows):
    return '[\n  '+',\n  '.join(f"⟨[{','.join(t)}], {str(flag).lower()}, {-m}⟩"
                                for t,flag,m,_ in rows)+']'


def chunks(grams):
    base=grams.read_file(grams.HERE/'endpoints/H00.gz')
    other=grams.read_file(grams.HERE/'endpoints/H01.gz')
    require(base['den']==3600000000000000000000 and other['den']==2*base['den'],'cap scales')
    table=list(trace_terms(grams,dict(base,id='H01')))
    verify=list(trace_terms(grams,other))
    require(all(t==s and e==f and b==a*2 for (t,e,a,_),(s,f,b,_) in zip(table,verify,strict=True)),
            'second table')
    correction=[]
    for (t,e,a,ts),(s,f,b,ys) in zip(table,trace_terms(grams,base),strict=True):
        require((t,e)==(s,f),'row mismatch')
        if a!=b:
            require((t,e) in [('TUV',False),('TVU',False)],'unexpected correction')
            require(all(i==j for (i,_),(j,_) in zip(ts,ys,strict=True)),'tags')
            correction.append((t,e,b-a,[(i,y-x) for (i,x),(j,y) in zip(ts,ys)]))
    parts={}
    for degree,limit in [(3,10),(4,5),(5,2)]:
        subset=[p for p in table if len(p[0])==degree]
        for j in range(0,len(subset),limit):
            parts['Terms'+str(len(parts))]=subset[j:j+limit]
    parts['ShiftTerms']=correction
    require(sum(len(v) for v in parts.values())==len(table)+len(correction),'lost rows')
    return parts


def formula(dest,parts):
    seq=[s for s in parts if s!='ShiftTerms']
    defs='\n\n'.join(f'def {s} : List Row := {rows_literal(p)}' for s,p in parts.items())
    steps=' ++ '.join(seq)
    reduces=','.join(seq)
    src=f"""import CQC.WeylRecords

{PRE}namespace {MOD}.Ledger
{OPEN}

{defs}

def core := {steps}

def total := core ++ ShiftTerms

def multiple : ℝ := 90000000000000000000000000

theorem multiple_pos : 0 < multiple := by unfold multiple;norm_num

theorem sum4 (f : Fin 4 → ℂ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  simp only [← add_assoc]
  rfl

theorem w0 : weight 0 = 1 := rfl
theorem w1 : weight 1 = -1 := rfl
theorem w2 : weight 2 = -7/200 := rfl
theorem w3 : weight 3 = -7/200 := rfl
theorem p0 : piece 0 = [U] := rfl
theorem p1 : piece 1 = [V] := rfl
theorem p2 : piece 2 = [U,V] := rfl
theorem p3 : piece 3 = [V,U] := rfl

theorem core_cost (v : Coeffs) :
    rowTotal core v = -(multiple:ℂ)*polynomial 0 v := by
  simp only [core,{reduces},List.cons_append,List.nil_append,rowTotal,Row.cost,
    Bool.false_eq_true,if_false,if_true,price,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,prices,polynomial,cost,sum4,w0,w1,w2,w3,p0,p1,p2,p3,
    termCost,multiple]
  push_cast
  ring

theorem total_cost (v : Coeffs) :
    rowTotal total v = -(multiple:ℂ)*polynomial (1/20) v := by
  rw [total,rowTotal_append,core_cost]
  simp only [ShiftTerms,rowTotal,Row.cost,Bool.false_eq_true,if_false,price,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,prices,polynomial,multiple]
  push_cast
  ring

theorem twice_cost (v : Coeffs) :
    rowTotal (core ++ core) v = -((2*multiple:ℝ):ℂ)*polynomial 0 v := by
  rw [rowTotal_append,core_cost]
  push_cast
  ring

end {MOD}.Ledger
"""
    save(dest,'WeylLedger',src)


def collect_row(dest,tag,rows,mini=False):
    prod=[(k,-v) for _,_,_,items in rows for k,v in items]
    res=collect_terms(prod)
    sh=write_series('summary',res)
    pl=write_plan('plan',prod+res)
    ns='Check'+tag
    defs=('def '+tag+' : List Row := '+rows_literal(rows)) if mini else ''
    imp='WeylRecords' if mini else 'WeylLedger'
    op='' if mini else 'open CQC.Cover.Weyl.Ledger'
    src=f"""import CQC.{imp}

{PRE}namespace {MOD}.{ns}
{OPEN}
{op}
{defs}
{sh}
{pl}

theorem passed : rowCheck {tag} summary plan = true := by decide +kernel

theorem equality : Recorded {tag} summary := recorded passed

#print axioms passed
#print axioms equality

end {MOD}.{ns}
"""
    save(dest,ns,src,res)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--smoke',action='store_true')
    p.add_argument('--formula',action='store_true')
    p.add_argument('--groups',action='store_true')
    p.add_argument('--centers',action='store_true')
    args=p.parse_args()
    sys.path.insert(0,str(args.source.resolve()))
    import grams
    (args.dest/'CQC').mkdir(exist_ok=True,parents=True)
    if args.centers:
        for code in ('H00','H01'):
            center(grams,args.dest,code)
    if args.formula or args.smoke or args.groups:
        parts=chunks(grams)
        if args.formula:
            formula(args.dest,parts)
        if args.smoke:
            collect_row(args.dest,'Short',[parts['Terms0'][0]],True)
            collect_row(args.dest,'Long',[next(p for l in parts.values() for p in l if len(p[0])==5)],True)
        if args.groups:
            for tag,group in parts.items():
                collect_row(args.dest,tag,group)


if __name__=='__main__':
    main()
