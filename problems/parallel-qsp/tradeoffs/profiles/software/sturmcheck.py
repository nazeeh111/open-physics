"""Independent check of profile.py by real critical-point isolation.

Run with python3 -BSO sturmcheck.py.
Only the standard library is used. Verification is by rational arithmetic,
integer sign variations for Sturm chains and explicit exponential remainders.
The package under test is called solely as a source of candidate values.
"""
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm, isqrt, factorial
from pathlib import Path
from random import Random
import json
import sys

seed = 203912
source = Path(__file__).resolve().parent
sys.path.insert(0, str(source))
import profile as test_package


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def primitive(p):
    p = trim(p)
    if not p:
        return []
    den = lcm(*(x.denominator for x in p))
    p = [x.numerator*(den//x.denominator) for x in p]
    f = gcd(*p)
    return [x//f for x in p]


def quotient(p,q):
    num, div = list(map(Q,p)), q[-1]
    result = [0]*max(0,len(p)-len(q)+1)
    while len(num) >= len(q):
        i = len(num)-len(q)
        c = num[-1]/div
        result[i] = c
        for j,b in enumerate(q):
            num[i+j] -= c*b
        num = trim(num)
    return primitive(result), primitive(num)


def deriv(p):
    return primitive([j*v for j,v in enumerate(p) if j])


def sturm(poly):
    sequence = [primitive(poly),deriv(poly)]
    while sequence[-1]:
        _, rem = quotient(*sequence[-2:])
        sequence.append([-a for a in rem])
    return sequence[:-1]


def sign(p,x):
    num,den=x.numerator,x.denominator
    s,scale = p[-1],1
    for c in p[-2::-1]:
        scale*=den
        s = s*num+c*scale
    return (s>0)-(s<0)


def variations(sequence,x):
    nz=[z for p in sequence if (z:=sign(p,x))]
    return sum(a!=b for a,b in zip(nz,nz[1:]))


def isolate(p,a,b,bits=115):
    # The derivative polynomial may contain repeated zeros, including
    # zeroes of the unweighted product. Drop the gcd before counting.
    sq,rem=quotient(p,sturm(p)[-1])
    check(not rem, ('squarefree',p))
    if len(sq)<=1:
        return []
    seq=sturm(sq)
    va,vb=variations(seq,a),variations(seq,b)
    work=[(a,b,va,vb)]
    zeros=[]
    while work:
        l,h,vl,vh=work.pop()
        if vl==vh:
            continue
        check(vl>vh,('sturm',l,h,vl,vh))
        if (h-l)*(1<<bits)<=1:
            # A single bracket can retain multiple roots if unresolved.
            zeros.append((l,h,vl-vh))
            continue
        t=(l+h)/2
        vt=variations(seq,t)
        work.extend([(l,t,vl,vt),(t,h,vt,vh)])
    check(sum(q for _,_,q in zeros)==va-vb,('isolation',p))
    return zeros


def exponential(r):
    """Rational enclosure by Taylor at |r|/2^k <= 1 and dyadic squaring."""
    r=Q(r)
    t=abs(r)
    depth=0
    while t>1:
        t/=2
        depth+=1
    if not t:
        return Q(1),Q(1)
    R=1<<224
    terms=68
    # Lower endpoint is floor of the partial sum times the precision.
    # Use a common denominator to avoid costly Fraction cancellation.
    a,b=t.numerator,t.denominator
    num,bpow,pow_a=1,1,1
    for j in range(1,terms+1):
        bpow*=b
        pow_a*=a
        num=num*b*j+pow_a
    denom=factorial(terms)*bpow
    check(2*R<factorial(terms+1), 'tail precision')
    lo=(R*num)//denom
    hi=lo+2
    for _ in range(depth):
        lo=lo*lo//R
        hi=(hi*hi+R-1)//R
    if r<0:
        return Q(R,hi),Q(R,lo)
    return Q(lo,R),Q(hi,R)


@lru_cache(None)
def squared_norm(rows):
    # Build R(t)=prod_i ((t-a_i)^2+b_i^2)^m_i explicitly.
    # Unlike the calculator this expands every integer exponent.
    degree=sum(m for a,b,m in rows)
    if not degree:
        return Q(1), Q(1)
    polynomial=[1]
    for a,b,m in rows:
        for _ in range(m):
            old=[0,0]+polynomial+[0,0]
            polynomial=[old[j+2]*(a*a+b*b)-2*a*old[j+1]+old[j]
                        for j in range(len(old)-2)]
    p=primitive(polynomial)
    # Do not rescale the derivative separately before subtracting 2R.
    D=primitive([(j+1)*c-2*p[j] for j,c in enumerate(p[1:]+[0])])
    end=Q(2*degree)
    candidates=[(Q(0),Q(0)),(end,end)]+[
        (a,b) for a,b,_ in isolate(D,Q(0),end)]
    LB=UB=Q(0)
    for l,h in candidates:
        low=exponential(-2*h)[0]
        high=exponential(-2*l)[1]
        for a,b,m in rows:
            nearest=max(Q(0),a-h,l-a)
            farthest=max(abs(l-a),abs(h-a))
            low*=(nearest*nearest+b*b)**m
            high*=(farthest*farthest+b*b)**m
        LB=max(low,LB)
        UB=max(high,UB)
    check(0 < LB <= UB and UB-LB < LB/(1<<87), ('norm output',rows))
    return LB,UB


def certificate(raw):
    """Return distinct count vectors with independent enclosures for C^4."""
    blocks=[tuple((Q(a),Q(b),m) for a,b,m in raw[name]) for name in ('A','B')]
    first,second=blocks
    rows=first+second
    target=(sum(m for _,_,m in rows)-1)//2
    l1,h1=squared_norm(first)
    l2,h2=squared_norm(second)
    denominator=(l1*l2,h1*h2)
    results={}
    for counts in product(*(range(m+1) for _,_,m in rows)):
        if sum(counts)!=target:
            continue
        numer=[(x,y,2*j) for (x,y,_),j in zip(rows,counts)]
        lo=hi=Q(4)
        for block in [numer[:len(first)],numer[len(first):]]:
            left,right=squared_norm(tuple(s for s in block if s[2]))
            lo*=left
            hi*=right
        results[counts]=(lo/denominator[1],hi/denominator[0])
    return results


def verify(raw, answer, results):
    rows=raw['A']+raw['B']
    check(answer['length']==sum(m for a,b,m in rows), 'length mismatch')
    chosen=answer['selected_counts']
    check(set(chosen)=={'A','B'} and
          all(len(chosen[s])==len(raw[s]) for s in ['A','B']),
          'count shape')
    key=tuple(chosen['A']+chosen['B'])
    check(all(type(c) is int for c in key) and key in results,'allocation')
    left,right=answer['log_C_squared_times_10^12']
    check(type(left) is int and type(right) is int and 0<=right-left<=2,
          'integer endpoint width')
    l,h=exponential(Q(2*left,10**12))[1], exponential(Q(2*right,10**12))[0]
    minimum=min(pair[0] for pair in results.values())
    check(l<=minimum, 'lower bound excludes optimum')
    check(results[key][1]<=h, 'witness exceeds upper bound')
    check(answer['stats']['nodes']==2*answer['stats']['leaves']-answer['stats']['norms'],
          'subdivision audit')


def square_root_text(v, places, upper=False):
    denominator=10**places
    scaled = v*denominator**2
    x=isqrt(scaled.numerator//scaled.denominator)
    if upper and x*x<scaled:
        x+=1
    return str(x//denominator)+'.'+str(x%denominator).zfill(places)


def nine():
    data=json.loads((source/'example.json').read_text())
    result=test_package.solve(data)
    cases=certificate(data)
    key=tuple(result['selected_counts']['A']+result['selected_counts']['B'])
    verify(data,result,cases)
    others=sorted((pair[0],k) for k,pair in cases.items() if k!=key)
    lo,hi=cases[key]
    check(hi<others[0][0], 'compressed optimum not proven unique')
    print('Nine-entry example',len(cases),'vectors. Winner',key,'next nearest',others[0][1])
    print('Chosen C^2',square_root_text(lo,22),square_root_text(hi,22,True))
    print('Other C^2 at least',square_root_text(others[0][0],22))
    print('Witness log interval',result['log_C_squared_times_10^12'])
    # Mutate independent copies, checking deliberate failures without
    # changing the stored input or calculator itself.
    rejected=0
    for i in range(8):
        bad=deepcopy(result)
        L,U=result['log_C_squared_times_10^12']
        if i==0: bad['length']+=1
        if i==1: bad['log_C_squared_times_10^12']=[L-1,U+1]
        if i==2: bad['log_C_squared_times_10^12']=[U,U+1]
        if i==3: bad['log_C_squared_times_10^12']=[L-1,L]
        if i==4: bad['selected_counts']['A'][0]=99
        if i==5: bad['selected_counts']['A'][1]=True
        if i==6: bad['selected_counts']={'A':list(others[0][1][:2]),
                                         'B':list(others[0][1][2:])}
        if i==7: bad['stats']['nodes']-=2
        try:
            verify(data,bad,cases)
        except ArithmeticError:
            rejected+=1
        else:
            raise ArithmeticError(('accepted tampering',i))
    print('Rejected malformed metadata, intervals or witnesses',rejected)
    print('Unique count vector corresponds to',
          3*2*1*3,'different occurrence selections')
    print('Independent C^2 enclosures by count vector')
    for vector,(l,h) in sorted(cases.items()):
        print(*vector,square_root_text(l,20),square_root_text(h,20,True))
    return result


def edge_profiles():
    yield {'A':[[0,0,1]],'B':[]}
    yield {'A':[],'B':[[-1,0,1]]}
    yield {'A':[],'B':[[0,0,3]]}
    yield {'A':[[0,0,1],[4,0,1]],'B':[[0,0,1]]}
    yield {'A':[[0,0,2],[0,0,3]],'B':[]}
    yield {'A':[[0,0,1],[0,1,1],[0,-1,1]],'B':[[0,1,2]]}
    yield {'A':[[0,'1/2',1]],'B':[]}
    yield {'A':[[0,str(Q(1,2)-Q(1,2**70)),1]],'B':[]}
    yield {'A':[[0,str(Q(1,2)+Q(1,2**70)),1]],'B':[]}
    yield {'A':[[1,0,2],[3,0,2]],'B':[[3,0,1],[1,-3,2]]}
    yield {'A':[[0,'1e-35',2],['1e-40','-1e-31',1]],
           'B':[['-1e25','1/1024',2]]}
    yield {'A':[[2**80,2**80-1,1],[1,-1,1]],'B':[[-2**84,2**86+1,1]]}
    yield {'A':[[1,0,1],[3,0,1]],'B':[[1,0,1],[3,0,2]]}
    yield {'A':[[0,0,3],[8,0,1]],'B':[[2,0,1],[0,0,2]]}
    yield {'A':[['-0.125','-.75',3]],'B':[['3/8','1E-9',2]]}


def random_profiles():
    rng=Random(seed)
    for _ in range(28):
        data={'A':[],'B':[]}
        for j in range(1+rng.randrange(5)):
            x=Q(rng.randrange(-25,41),1+rng.randrange(11))
            y=Q(rng.randrange(-6,7),1+rng.randrange(7))
            data[rng.choice(['A','B'])].append([str(x),str(y),1+rng.randrange(2)])
        if sum(t[2] for t in data['A']+data['B'])%2==0:
            (data['A'] or data['B'])[0][2]+=1
        yield data


def many_cases():
    count=checked=ties=0
    maximum_error=0
    for data in [*edge_profiles(),*random_profiles()]:
        cases=certificate(data)
        prediction=test_package.solve(data)
        verify(data,prediction,cases)
        a,b=prediction['log_C_squared_times_10^12']
        maximum_error=max(maximum_error,b-a)
        checked+=len(cases)
        possible=[vec for vec,(left,_) in cases.items()
                  if left<=min(pair[1] for pair in cases.values())]
        ties+=len(possible)>1
        count+=1
    print('Edge and random cases',count,'vectors',checked,'nonisolated count minima',ties,
          'maximum integer width',maximum_error)


if __name__=='__main__':
    nine()
    many_cases()
    print('Independent extrema computed',squared_norm.cache_info().currsize)
