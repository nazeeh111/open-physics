"""Compare fresh packed proof schedules with the original real leaf layout."""
from pathlib import Path
import re,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from record_replay import require
import kernel_batch as k
import row_snapshot
import triangle_rows as base
import packed_rows as fast
import matrix_archive


def test(i,entry):
    guard={n:s for j,n,s in k.stages(i,entry,original=True) if j==0}
    old=dict(base.steps(i,entry,guard))
    new=dict(fast.steps(i,entry,guard))
    require(list(old)==list(new),"proof schedule changed")
    changed=[name for name in old if old[name]!=new[name]]
    require(len(changed)==4*entry[1]["leaves"],"leaf count")
    for n in changed:
        reports=lambda text: re.findall(r"^#print axioms (\S+)",text,re.M)
        require(reports(old[n])==reports(new[n]) and len(reports(new[n]))==1,n)
        require("decide +kernel" in new[n] and "sorry" not in new[n],n)
        require(("PackedSum.correct" in new[n])!=("quickPass_eq" in new[n]),n)
    verified={}
    for j,n,s in k.stages(i,entry,single_step=True):
        require(j==0 and n not in verified,n)
        verified[n]=s
        if n==f"ProofMatrix{i:04d}":
            break
    require(new==verified,"different driver source")
    stubs=dict(proofs={n:dict(source=v) for n,v in new.items()})
    deps=row_snapshot.readers(stubs,new)
    require(set(deps)==set(fast.LANES+fast.EXTRA+[
        "BlockAssembly","BlockAttachment","JetReflection","JetTriangle"]),deps)
    for index,n in enumerate(deps):
        text=(HERE/"CQC"/(n+".lean")).read_text()
        local=set(re.findall(r"^import CQC\.(\w+)$",text,re.M))&set(deps)
        require(local<=set(deps[:index]),(n,local))
    print("Compared",i,len(new),"sources.",len(changed),"table or pivot proofs replaced.")
    print("All guards, data, plans, original claims and leaf joins retained.")


def main():
    import typed_frontier
    from test_kernel_batch import proof_graph
    data=typed_frontier.decoded()
    records={k:r for g in matrix_archive.load().values()
             for k,r in g["entries"].items() if k.startswith("rB")}
    for i in [576,591]:
        t,ds=data[i]
        label="r"+t
        entry=(label,records[label],ds[1][1],ds[0][1])
        test(i,entry)
        print("Complete graph size",proof_graph(i,entry))


if __name__=="__main__":
    main()
