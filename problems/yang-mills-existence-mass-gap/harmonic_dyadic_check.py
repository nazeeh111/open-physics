"""Exact translated parent, terminal costs and dyadic profile tests."""
from fractions import Fraction as Q

def choices(x,a,u):
    return (x,) if (x-a)%(2*u)==0 else (x-u,x+u)


def parents():
    count = wrong = 0
    for s in (1,2,4,8,16,32,64):
        for H in (4*s+1,5*s+3):
            for x in range(H-s,H):
                for a in range(s):
                    z = x
                    u = 1
                    while u<s:
                        ch=choices(z,a,u)
                        matched=choices(z+s,a,u)
                        assert matched==tuple(v+s for v in ch)
                        assert choices(z+s-H,a-H,u)==tuple(v-H for v in matched)
                        wrong += choices(z+s-H,a,u)!=tuple(v-H for v in matched)
                        z=ch[0]
                        u*=2
                        count+=1
                    assert abs(z-x)<s
    return count,wrong


def profile():
    checks=bad=0
    for k in range(1,15):
        n=2**(8*k)
        for h in range(k+1):
            s=2**(8*h)
            target=2**(4*h+min(h,k-h))
            total=Q(0)
            for j in range(3*k+1):
                u=2**(8*j)
                threshold=Q(1,2**j)+Q(1,2**abs(k-j))
                total += min(1,Q(s,u))*Q(2**(4*j),1)/threshold
            assert total<=4*target
            checks+=1
            bad += total>2*2**(4*h)
    return checks,bad


def rates():
    checks=0
    for j in range(1,50):
        n=2**j
        beta=n**5
        s=n**3
        assert beta**4*s**4 <= beta**7
        assert (beta*n**5)**2 <= beta**7
        assert (beta**3*n)**2 <= beta**7
        assert n**5==beta
        checks+=4
    return checks


if __name__=="__main__":
    print("parents, wrong period choices:",*parents())
    print("profile checks and missing weights:",*profile())
    print("squared rate inequalities:",rates())
