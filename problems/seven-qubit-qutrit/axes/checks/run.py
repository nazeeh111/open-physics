"""Full replay with standard-library Python. Execute with python3 -IB run.py."""
from pathlib import Path
import sys, json, hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import axes
import five
import impurity

def require(ok,label):
    if not ok:raise ValueError(label)

def three():
    for name,sign in [('axes',0),('minus',-1),('plus',1),('mixed',-2)]:
        data=json.loads((here/(name+'.json')).read_bytes())
        row={}
        constant,radius=axes.verify(data,sign,row.update)
        require(len(data['equations'])==427 and len(data['tests'])==1314,'three-copy term counts')
        require(len(row)==1133,'moment count')
        print(name,'constant',constant,'radius',radius,flush=True)
        # Undo the largest equation contribution and check that the change
        # is detected by the bound itself, independently of a data checksum.
        word,c=max(data['equations'],key=lambda u:abs(u[1]))
        for j,x in axes.eq(tuple(map(int,word))).items():axes.put(row,j,-x*c)
        t=row.pop(axes.unit,0)+sum(abs(x) for x in row.values())
        k,b={0:(3,10),-1:(5,426),1:(5,384),-2:(100,42837)}[sign]
        require(k*t>=b*data['scale'],'omitted equation was not detected')
        print(name,'omitting',word,'destroys the estimate',flush=True)

def parity():
    d=five.load()
    require(len(d['tests'])==1646 and sum(len(y)for _,_,_,y in d['tests'])==20034,
            'four-copy term counts')
    h=hashlib.sha256()
    def record(x,n):
        h.update(f'{x} {n}\n'.encode())
    five.verify(d,record)
    require(h.hexdigest()=='1204b4c45080550773f1cce98a2021a3e3807d08d5bab5076f37ce84a1398030',
            'signed coefficient cross-check')
    print('Signed coefficients',h.hexdigest(),flush=True)
    impurity.build(five.variables(),d)

if __name__=='__main__':
    three()
    parity()
    print('Four spectral inequalities and the parity calculation verified.')
