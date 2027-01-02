"""Compare the literal report check against the earlier grammar."""
import sys,re,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from row_snapshot import exact_report


def previous(n,line):
    return bool(line == f"'{n}' does not depend on any axioms" or
                re.fullmatch(re.escape("'"+n+"' depends on axioms: ")+
                             r"\[propext(?:, Classical.choice)?(?:, Quot.sound)?\]",line))


def compare(n):
    items=["propext","Classical.choice","Quot.sound","sorryAx","native_decide","", "extra"]
    lines=["'"+n+"' depends on axioms: ["+", ".join(t)+"]"
           for k in range(5) for t in itertools.product(items,repeat=k)]
    lines.append("'"+n+"' does not depend on any axioms")
    for line in lines:
        for x in [line,line+" ",line.replace(n,"wrong"),line[:-1],line+"\n",line.replace("propext","")]:
            if previous(n,x)!=exact_report(n,x):
                raise ValueError((n,x))
    if sum(exact_report(n,line) for line in lines)!=5:
        raise ValueError("unexpected number of permitted reports")
    print("Same strict results for",n,"on",6*len(lines),"inputs.")


if __name__=="__main__":
    compare("CQC.Cover.x")
    compare("CQC.Cover.ExpandedRows.sharp")
    compare("CQC.Cover.l'₀")
