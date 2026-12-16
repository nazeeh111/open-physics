"""Exact tree current, phase and shift tests for the sharp comparison."""
from fractions import Fraction as Q
from itertools import product

def trees():
    all_depths=deep=discard=counter=0
    for R in range(1,340):
        generation=[R]
        total=0
        while generation:
            assert sum(generation)<=R
            for beta in (1,2,5,11,31,127,401):
                large=sum(a>beta for a in generation)
                assert large*beta<=R
                discard += large
            all_depths+=1
            total += sum(generation)
            generation=[l for r in generation if r>1 for l in (r//2,r-r//2)]
        if total>R: counter+=1
        deep+=R>128
    return all_depths,deep,discard,counter

def shifts():
    n=miss=0
    for x,y,a,b in product(range(-2,4),range(-3,3),range(-5,5),range(1,5)):
        g=x*x
        h=y*y
        # Gauge-independent scalar endpoint identity f=t^3/3.
        e=lambda u,v: Q(u**3-v**3,3)-u*u*(u-v)
        assert e(x,y)+e(y,x)==(h-g)*(x-y)
        lhs=-Q(b,2)*(x-y)**2+Q(a,2)*(g+h)*(x-y)
        rhs=-Q(b,2)*(x-y-Q(a,2*b)*(g+h))**2+Q(a*a,4*b)*(g*g+h*h)
        assert rhs-lhs==Q(a*a,8*b)*(g-h)**2
        diff=x-y-Q(a,2*b)*(g-h)
        bound=(x-y)**2-Q(abs(a),b)*(abs(e(x,y))+abs(e(y,x)))
        assert diff**2>=bound
        miss+=diff**2<(x-y)**2
        n+=1
    return n,miss
if __name__=="__main__":
    print("tree levels, long roots, discarded nodes, excessive whole-tree currents",*trees())
    print("sharp shift comparisons, failures of lossless shifts",*shifts())
