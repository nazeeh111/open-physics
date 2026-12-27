"""Proof modules for both orientations of the unit-mean estimate."""
from square import (MULT,all_groups,monomials,matrices,verify,recenter,digits)
from coefficient_route import (write_series,write_plan,collect_terms,require)
from ordinary import word,make_list
import argparse
from pathlib import Path
import json
import sys

NS='CQC.Cover.Weyl.Square'
TITLE='''set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
noncomputable section
'''
OPEN='open CQC.Cover.Packed CQC.Cover.Weyl.Letter'


def save(d,tag,src,res=None):
    p=d/'CQC'/(tag+'.lean')
    p.write_text(src)
    if res is not None:
        (d/(tag+'.json')).write_text(json.dumps(res))
    print(tag,p.stat().st_size,len(res or []),flush=True)


def split(terms,limit=11000):
    arr=[]
    prev=0
    for t in terms:
        n=len(t[3])
        if prev+n>limit or not arr:
            arr.append([])
            prev=0
        arr[-1].append(t)
        prev+=n
    return arr


def wordsOf(rows):
    return '[\n  '+',\n  '.join(f"⟨[{','.join(t)}], {flag or 'T'}, {m}⟩"
                                for t,flag,m,_ in rows)+']'


def forms(data):
    return {a:{f'Word{a}C{i}':q for i,q in enumerate(split(arr))} for a,arr in data.items()}


def counts(grams):
    return forms({tag:list(monomials(grams,desc)) for tag,desc in all_groups().items()})


def complete_set(grams):
    return {s:list(monomials(grams,v)) for s,v in all_groups().items()}


def steps(v):
    return ' ++ '.join(v)


def proofs(dest,lab,parts):
    defs='\n\n'.join(f'def {p} : List TraceRow := {wordsOf(rows)}' for p,rows in parts.items())
    expr=f'def rows{lab} := '+steps(list(parts))
    scalar='''def multiple : ℝ := '''+str(MULT)+'''

theorem positive : 0 < multiple := by unfold multiple;norm_num
''' if lab=='Root' else ''
    imp='WeylSquareCheck' if lab=='Root' else 'SquareRoot'
    if lab=='Root':
        goal='-(multiple:ℂ)*target 0 0 w'
        normal='target,correction,skewTerm,'
    else:
        a,b=('first','second') if lab[0]=='U' else ('second','first')
        i=lab[-1]
        goal=f'''-(multiple:ℂ) * ent w [T,T] *
      ((oriented w {a} {b} (vertexL {i}) (vertexG {i}) -
        oriented w {a} {b} (vertexL 0) (vertexG 0))/2)'''
        normal=''
    source=f"""import CQC.{imp}

{TITLE}namespace {NS}.Weights
{OPEN}
open CQC.Cover.Physical.Bloch

{scalar}
{defs}

{expr}

theorem equal{lab} (w : Coeffs) :
    total rows{lab} w = {goal} := by
  simp only [rows{lab},{','.join(parts)},List.cons_append,List.nil_append,
    total,TraceRow.cost,aux,{normal}
    oriented,symmetric,simpson,reading,test,first,second,
    Expr.two,Expr.distribute,Expr.jordan,Expr.sub,paired,direct,through,ent,
    CQC.MomentCost.c,CQC.MomentCost.fee]
  norm_num [vertexL,vertexG,multiple]
  ring

#print axioms equal{lab}
end {NS}.Weights
"""
    if lab in ('U3','V3'):
        source=source.replace('norm_num [vertexL,vertexG,multiple]',
                              'norm_num [vertexL,vertexG,multiple,show (3 : Fin 4).val = 3 by rfl]')
    save(dest,'Square'+lab,source)


def generate_columns(dest,groups):
    for lab,parts in groups.items():
        for tag,rows in parts.items():
            terms=[t for x in rows for t in x[3]]
            res=collect_terms(terms)
            sh=write_series('summary',res)
            pl=write_plan('plan',terms+res)
            src=f"""import CQC.Square{lab}

{TITLE}namespace {NS}.Check{tag}
{OPEN}
open CQC.Cover.Weyl.Square.Weights

{sh}
{pl}

theorem passed : checkRows {tag} summary plan = true := by decide +kernel

theorem checkedRows : Encoded {tag} summary := encode passed

#print axioms passed
#print axioms checkedRows

end {NS}.Check{tag}
"""
            save(dest,'Check'+tag,src,res)


def generate_matrices(small,data,dest,tag):
    for i,(words,k,terms) in enumerate(matrices(small,data,tag)):
        res=collect_terms(terms)
        sh=write_series('summary',res)
        pl=write_plan('plan',terms+res)
        label=f'Small{tag}Block{i}'
        src=f"""import CQC.WeylSquareCheck
import CQC.Lift{label}

{TITLE}namespace {NS}.{label}
{OPEN}
open CQC.Cover.Packed.Gram{label}

def names : Words := {make_list(words)}

def raw := entry 75 fullRows

{sh}
{pl}

theorem short_words : short names = true := by decide +kernel

theorem reduction : reduceOK 75 raw = true := by decide +kernel

theorem passed : plan.proves (ordinary names raw {k}) summary 0 = true := by decide +kernel

theorem result : Minus summary :=
  matrix_sign short_words reduction full_positive (by unfold light;decide +kernel)
    (by decide +kernel) passed

#print axioms reduction
#print axioms passed
#print axioms result

end {NS}.{label}
"""
        save(dest,'Sort'+label,src,res)


def generate_constraints(grams,dest,tag,ms):
    for b,rows,terms in zip('UV',ms,recenter(grams,ms),strict=True):
        res=collect_terms(terms)
        sh=write_series('summary',res)
        pl=write_plan('plan',terms+res)
        entries='[\n  '+',\n  '.join(f'({word(digits(k))}, {v})' for k,v in rows)+']'
        label='SquareCenter'+tag+b
        src=f"""import CQC.WeylSquareCheck

{TITLE}namespace {NS}.{label}
{OPEN}

def front : MultisetTerms := {entries}

{sh}
{pl}

theorem passed : zeroCheck front {b} summary plan = true := by decide +kernel

theorem result : Minus summary := center_sign (b := {b}) (by decide) passed

#print axioms passed
#print axioms result

end {NS}.{label}
"""
        save(dest,label,src,res)


def join(xs,op):
    a=xs[0]
    for b in xs[1:]:
        a=f'({a}.{op} {b})'
    return a


def merge_total(dest,lab,parts):
    ids=['Check'+tag for tag in parts]
    names=[s+'.summary' for s in ids]
    lemmas=[s+'.checkedRows' for s in ids]
    imports='\n'.join('import CQC.'+s for s in ids)
    src=f"""{imports}

{TITLE}namespace {NS}.Weights
{OPEN}

def sum{lab} := {join(names,'merge')}

theorem encoded{lab} : Encoded rows{lab} sum{lab} :=
  {join(lemmas,'join')}

#print axioms encoded{lab}

end {NS}.Weights
"""
    save(dest,'Sum'+lab,src)


def checked_case(dest,tag,groups):
    i,j=map(int,tag)
    labels=['Root']+(['U'+tag[0]] if i else [])+(['V'+tag[1]] if j else [])
    ids=['Check'+t for lab in labels for t in groups[lab]]
    mat=[f'Small{tag}Block{b}' for b in range(4)]
    cen=[f'SquareCenter{tag}{c}' for c in 'UV']
    terms=[]
    for dep in ids+['Sort'+b for b in mat]+cen:
        terms.extend(json.loads((dest/(dep+'.json')).read_bytes()))
    require(not collect_terms(terms),('final discrepancy',tag))
    pl=write_plan('finalPlan',terms)
    imports='\n'.join('import CQC.'+s for s in ['Sum'+lab for lab in labels]+
                      ['Sort'+b for b in mat]+cen)
    lhs=join(['sum'+lab for lab in labels],'merge')
    rhs=join([s+'.summary' for s in mat+cen],'merge')
    el=join(['encoded'+lab for lab in labels],'join')
    er=join([s+'.result' for s in mat+cen],'join')
    exp=steps(['rows'+lab for lab in labels])
    eqproof='exact equalRoot w' if i==j==0 else (
        'simp only [total_append,'+','.join('equal'+lab for lab in labels)+',target]\n  ring')
    src=f"""{imports}

{TITLE}namespace {NS}.Vertex{tag}
{OPEN}
open CQC.Cover.Weyl.Square.Weights

def targetPart := {lhs}
def screen := {rhs}

theorem columns : Encoded ({exp}) targetPart := {el}

theorem signed : Minus screen := {er}

theorem target_match (w : Coeffs) :
    total ({exp}) w = -(multiple:ℂ)*target {i} {j} w := by
  {eqproof}

{pl}

theorem passed : finalPlan.accepts (targetPart.merge screen) = true := by decide +kernel

theorem result : Suffices {i} {j} := verified positive target_match columns signed passed

#print axioms target_match
#print axioms passed
#print axioms result

end {NS}.Vertex{tag}
"""
    save(dest,'Vertex'+tag,src)


def end(dest):
    pairs=[f'{i}{j}' for i in range(4) for j in range(i+1)]
    imports='\n'.join('import CQC.Vertex'+x for x in pairs)
    source=f"""{imports}

{TITLE}namespace {NS}
{OPEN}
open CQC.Cover.Physical.Bloch

theorem all_vertices : ∀ i j, j ≤ i → Suffices i j := by
  intro i j hij
  have h (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r;decide
  rcases h i with rfl|rfl|rfl|rfl <;> rcases h j with rfl|rfl|rfl|rfl <;>
    first | exact False.elim ((by decide : ¬ _ ≤ _) hij) | exact Vertex00.result |
      exact Vertex10.result | exact Vertex11.result | exact Vertex20.result |
      exact Vertex21.result | exact Vertex22.result | exact Vertex30.result |
      exact Vertex31.result | exact Vertex32.result | exact Vertex33.result

theorem all_cases : SmallChecks := ten all_vertices

theorem small : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Application.Regional (1/4000) x z :=
  Application.square_input all_cases

#print axioms all_vertices
#print axioms all_cases
#print axioms small
end {NS}
"""
    save(dest,'SmallProved',source)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--cases',nargs='+')
    for k in ['formulas','rows','matrices','centers','final','everything']:
        p.add_argument('--'+k,action='store_true')
    a=p.parse_args()
    sys.path.insert(0,str(a.source.resolve()))
    import grams,small
    dest=a.dest
    (dest/'CQC').mkdir(exist_ok=True,parents=True)
    data=grams.read_file(grams.HERE/'small.gz')
    tags=a.cases or list(data)
    groups=counts(grams)
    if a.formulas or a.everything:
        for k,g in groups.items():proofs(dest,k,g)
    if a.rows or a.everything:
        generate_columns(dest,groups)
        for k,g in groups.items():merge_total(dest,k,g)
    for tag in tags:
        if a.matrices or a.everything:generate_matrices(small,data,dest,tag)
        if a.centers or a.everything:
            if a.everything:
                centers=verify(grams,small,data,tag,complete_set(grams),True)
            else:
                centers=json.loads((dest/'center'/(tag+'.json')).read_bytes())
            generate_constraints(grams,dest,tag,centers)
        if a.final or a.everything:checked_case(dest,tag,groups)
    if a.final or a.everything:end(dest)


if __name__=='__main__':
    main()
