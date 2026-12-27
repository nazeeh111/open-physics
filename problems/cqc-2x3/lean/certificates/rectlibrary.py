"""The common unit trace proofs for all rectangle comparisons."""
from pathlib import Path
import argparse
import json
from rectparts import unit, check_unit, catalog
from coefficient_route import require, write_plan

ROOT="CQC.Cover.Weyl.Rectangle"
PRE="""set_option maxHeartbeats 80000000
set_option maxRecDepth 32000
noncomputable section
"""
OPEN="open CQC.Cover.Packed CQC.Cover.Weyl.Letter CQC.Cover.Weyl.Square"


def name(t):
    return 'P'+t[0]+('aux' if t[1] else '')


def make(p,arr):
    label=name(p)
    src=unit(*p)
    summary=check_unit(*p,src)
    require(max(abs(v) for k,v in summary)<2**23,"size")
    arr[label]=summary
    nodes='[\n  '+',\n  '.join(f'({k},{v})' for k,v in summary)+']'
    plan=write_plan('route',src+summary)
    return f"""
namespace {label}

def data : Nodes := {nodes}

def term : Pattern := ⟨[{','.join(p[0])}], {'U' if p[1] else 'T'}, data⟩

{plan}

theorem test : term.tested route = true := by decide +kernel

theorem valid : term.Correct := term.of_test test

#print axioms test
#print axioms valid

end {label}
"""


def source(dest):
    (dest/"CQC").mkdir(parents=True,exist_ok=True)
    terms=catalog()
    require(len(terms)==90 and len(set(map(name,terms)))==90,"term library")
    arr={}
    for j in range(10):
        batch=terms[j::10]
        prefix=f"""import CQC.WeylPattern

{PRE}namespace {ROOT}.Library
{OPEN}
"""
        text=prefix+''.join(make(p,arr) for p in batch)+f'\nend {ROOT}.Library\n'
        tag=f"RectLibrary{j}"
        (dest/"CQC"/(tag+".lean")).write_text(text)
        print(tag,len(batch),len(text),flush=True)
    (dest/"units.json").write_text(json.dumps(arr))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('dest',type=Path)
    source(p.parse_args().dest)
