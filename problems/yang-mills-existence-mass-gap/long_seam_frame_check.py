"""Integer translates and geometric costs for straight dyadic products."""
from itertools import product

def origins():
    checked=0
    wrong=0
    for H,t in [(65,16),(99,16),(131,32),(257,32),(271,64)]:
        for ell in (1,2,4,8,16):
            if ell>t: continue
            s=1
            while s<ell:
                for x in range(H):
                    for a in range(t):
                        congr=(x-a)%(2*s)
                        assert congr==(x+ell-a)%(2*s)
                        # Crossing a seam requires carrying the lift shift.
                        if x+ell>=H and congr!=(x+ell-H-a)%(2*s): wrong+=1
                        checked+=1
                s*=2
    return checked,wrong

def geom():
    n=0
    for i in range(24):
        for j in range(i+1):
            # put t=4^i, ell=4^j, dyadic powers in sqrt lengths.
            total=sum(min(2**(i+u),2**(i+2*j-u)) for u in range(i+1))
            assert total<=3*2**(i+j)
            n+=1
    return n
if __name__=='__main__':
    print('parent congruences and ignored seam translations',origins())
    print('weighted square geometric schedules',geom())
