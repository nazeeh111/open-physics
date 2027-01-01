"""Emit the actual 1268 moving-checkpoint example, including its contact header."""
from pathlib import Path
import argparse
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch
import motion
import tail_checkpoints
from record_replay import require


def emit(prepared,dest):
    entry=kernel_batch.archive(prepared)[1268]
    path="1111101"
    require(entry[0]=="rT04_0002" and motion.line(entry[2],path)==
            (8334311882449,444,444,-55201637269504),"wrong moving ticket")
    header=next(tail_checkpoints.generate(1268,entry,1))
    items=[(n,(HERE/"CQC"/(n+".lean")).read_text()) for n in
           ["ContactCheckpoint","ProbeSplit","MovingCheckpoint","MovingKeys"]]
    items+=[header,*motion.modules(1268,entry,path,size=64,group=2)]
    require(len(items)==len(dict(items))==15,"input graph")
    dest.mkdir()
    for n,body in items:
        with (dest/(n+".lean")).open("x") as f:
            f.write(body)
    print("Generated 15 files. No Lean check has run.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prepared",type=Path)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    emit(args.prepared,args.output)
