"""Check all specified files including repeated and superseded records."""
from check import *
from sign_check import sign_check
import lzma
SYM=[
 ('order26/candidates-sparse-part.g6',6,'43ff4a62d37461ed61dc5589ffc44cf92bc8528eb8b3a594e67b92f064e3d35e'),
 ('symmetric/u.28.2.g6',4193,'4466a7129d130a68c7c211c101630add2e55f809bd72173542bd2fee9642babb'),
 ('symmetric/big30.g6',2798,'96ad511c7251d869df4ac9b805e1de5edfac280b3823daaf41667da6ca07d6f3'),
 ('symmetric/open_all.g6',64,'f145fd06d63714436aea689e589aa96ba732e57da02cfbe52814873bcdf57d25')]
def main(files,cert,base):
    count=0;stats=Counter()
    with lzma.open(cert,'rt') as stream:
        for name,n,digest in files:
            data=(base/name).read_bytes()
            assert hashlib.sha256(data).hexdigest()==digest
            lines=data.splitlines()
            assert n==len(lines)
            for i,x in enumerate(lines,1):
                count+=1
                pos,k,p=json.loads(stream.readline())
                assert pos==count
                try:
                    g=decode(x)
                    if k=='S':sign_check(g,p)
                    else:geometry(g,k,p)
                except Exception:
                    print('Failed on',name,i,k);raise
                stats[len(g),k]+=1
            print(name,n,'checked',flush=True)
        assert not stream.read()
    print(count,'exclusions verified',sorted(stats.items()))
if __name__=='__main__':main(SYM,'cert/sym.jsonl.xz',Path('ref/ks/robot-research/data'))
