"""Integer lift comparisons on short odd cycles, including seam resampling."""
from itertools import product


def steps(x, h):
    k=h//2
    return tuple((x[(i+1)%len(x)]-v+k)%h-k for i,v in enumerate(x))


def lifted(x,h):
    v=[x[0]]
    for d in steps(x,h):
        v.append(v[-1]+d)
    return v[:-1],(v[-1]-v[0])//h


def check(h,n):
    valid=wrap=bad=0
    for tail in product(range(h), repeat=n-1):
        x=(0,)+tail
        phi,w=lifted(x,h)
        newphi,_=lifted(tuple((z+1)%h for z in x),h)
        assert (sum(newphi)-sum(phi)-n)%(h*n)==0
        for base in range(n):
            # Resample the two sites following the fixed left endpoint.
            indices=[(base+i)%n for i in range(1,3)]
            for a,b in product(range(h),repeat=2):
                y=list(x)
                y[indices[0]]=a
                y[indices[1]]=b
                psi,v=lifted(y,h)
                s=steps(x,h)
                t=steps(y,h)
                diff=[s[(base+i)%n]-t[(base+i)%n] for i in range(3)]
                local=2*diff[0]+diff[1]
                offset=(sum(phi)-sum(psi)-local)%(h*n)
                if w!=v:
                    assert abs(sum(diff))>=h
                    bad+=int(offset!=0)
                    continue
                assert not offset
                valid+=1
                wrap+=int(0 in indices)
    assert bad and wrap
    return valid,wrap,bad


if __name__=='__main__':
    print("equal-winding checks, seam checks, missing-winding failures",
          *map(sum,zip(check(3,4),check(5,4))))
