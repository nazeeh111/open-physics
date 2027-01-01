"""A nonnegative layer certificate for the geometric improvement."""
from math import isqrt
from fractions import Fraction as F
from free import table
import verify as v
if not __debug__:
    raise RuntimeError("Keep assertions on")

H=10**8
M=100
T=14


def integrate(A):
    # Time t=j/M. The coefficient of layer k relative to weight 1/n
    # in the original Gaussian is n times its cumulative hazard weight.
    cuts=[v.stratum(i) for i in range(v.n)]
    weights=[[] for _ in range(v.n)]
    factors=[]
    def floor(t):
        return t*v.U//M
    def exp_bound(i,high):
        return v.expneg(floor(i) if high else floor(i)+1)[int(high)]
    for i in range(T*M):
        lo=exp_bound(i,False)-exp_bound(i+1,True)
        root=1+isqrt(8*(i+1)*H**2//M)
        assert root*root*M>=8*(i+1)*H**2 and lo>0
        factors.append((lo*H**2)//(root*v.U))
        dt=[max(0,min(l,floor(i)-b)) for a,b,l,h in cuts]
        for col,out in zip(zip(*A),weights,strict=True):
            out.append((H*v.n*sum(x*y for x,y in zip(col,dt)))//(v.scale*v.U))
    least=None
    for j,col in enumerate(weights):
        left=[x*y for x,y in zip(factors,col)]
        for k in range(j+1):
            val=sum(x*y for x,y in zip(left,weights[k]))
            least=min(least or (val,j,k),(val,j,k))
    print("layers",len(A),"time bins",len(factors),"minimizing pair",least[1]+1,least[2]+1)
    return F(least[0],H**3)


def coefficient(A):
    B=integrate(A)
    c=B*F(159,160)**5
    factor=F(712,100)
    assert (factor*v.s)**6 < 8*(4*v.P["PL"]/3)**2
    gain=c*factor*F(160931136,10**12)
    print("matrix minimum x10^12 down",B*10**12//1)
    print("additive numerator gain x10^12 down",gain*10**12//1)
    return gain


if __name__=="__main__":
    for a,floor in ((v.kernel_table(),206803706),(table(),48178145)):
        assert coefficient(a)>F(floor,10**12)
    # Downward-rounded inputs from verify.py and free.py. The cost
    # denominator is the upward-rounded output of cost.py.
    combined=F(5305131527638+48178145,1024125381010)
    assert F(5178702815699+206803706,10**12)>F(5178909,10**6)
    assert combined>F(5180205,10**6)
    print("cost-corrected bound x10^12 down",combined*10**12//1)
    # The separate threshold calculation gives stronger lower numerators.
    for score,w,price,target in [(5305181159430,4338546,1024125381010,5180253),
                                 (5178816464223,18623124,10**12,5179023)]:
        gain=F(712,100)*F(159,160)**5*F(w,10**8)*F(160931136,10**12)
        ratio=(F(score,10**12)+gain)/F(price,10**12)
        assert ratio>F(target,10**6)
        print("threshold score with cost and gain x10^12 down",ratio*10**12//1)
