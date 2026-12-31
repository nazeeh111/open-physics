"""Enumerate distinct cyclic strip codes modulo reversal, layer swap, and shorter repeats."""
from stacks import *
from pathlib import Path
def orbit(word):
    return {u[j:]+u[:j] for u in [word,word[::-1],word.swapcase(),word[::-1].swapcase()] for j in range(len(word))}
def canonical(word):
    while any(word[:j]*(len(word)//j)==word for j in range(1,len(word))):
        word=next(word[:j] for j in range(1,len(word)) if word[:j]*(len(word)//j)==word)
    return min(orbit(word))
def words(lo=1,hi=5):
    return [x for n in range(lo,hi+1) for t in itertools.product('STst',repeat=n) if canonical(x:=''.join(t))==x]
def lists():
    base=['bcc']+words()
    long=['S'*(m-1)+'T' for m in (6,7,8,10,12,16)]
    long+=['S'*(m-1)+'s' for m in (6,7,9,12)]
    long+=['S'*m+'s'*m for m in (3,4,5,7)]
    long+=['SSSSTT','SSSTST','SSTSSTT','SSTSTT','SSTTST','TSSSTT','SSSStt','SSTtsST','SSStSSStt','SSTTssTT','STSTSt','SSSSsSSSs','StsStst','SSSSSTSSSSTSSST']
    pool={canonical(y) for y in long}
    holdout=sorted(pool-set(base),key=lambda a:(len(a),a))
    return base,holdout
def run(name='results/stacks.jsonl'):
    doc=Path(name)
    done={}
    if doc.exists():
        for line in doc.read_text().splitlines():
            row=json.loads(line)
            assert row['word'] not in done
            done[row['word']]=row
    a,b=lists()
    print('train',len(a),'test',len(b),'resume',len(done),flush=True)
    for k,word in enumerate(a+b):
        if word in done:continue
        row=trial(word)
        row['set']='control' if word=='bcc' else ('train' if word in a else 'test')
        with doc.open('a') as f:f.write(json.dumps(row,separators=(',',':'),allow_nan=False)+'\n')
        print(k,word,row.get('N'),row.get('p2',{}).get('cost'),row.get('issue',''),row['elapsed'],flush=True)
if __name__=='__main__':run(*sys.argv[1:])
