"""Integer and rational checks of the radial walk and all-nonreal witness.

All sign, product, indicator and interval comparisons use integers or
fractions. Decimal display uses integer square roots. These finite checks
are separate from the proof of the uniform estimate.
"""
from fractions import Fraction as F
from itertools import product
from math import prod, isqrt
from pathlib import Path
from argparse import ArgumentParser
from random import Random


def need(ok,reason):
    if not ok:
        raise ArithmeticError(reason)


def first_cross(steps):
    heights=[0]
    for j,l in enumerate(steps):
        s=heights[-1]
        need(l==0 or l<0 and s>=-l or l>s,('legal move',j,s,l))
        heights.append(s+l)
        need(heights[-1]>=0,'nonnegative')
    H=max(heights)
    y=H
    end=len(steps)
    selected=[]
    while y>1:
        j=next(i for i in range(end) if heights[i+1]>=y)
        need(steps[j]>0 and steps[j]*2>y and heights[j]<y,'crossing')
        selected.append(j)
        y-=steps[j]
        end=j
    need(sum(steps[j] for j in selected)>=H-1,'short witness')
    need(len(selected)<=H.bit_length(),'logarithmic count')
    return H,len(selected)


def walk():
    words=points=0
    for digits in product(range(6),repeat=6):
        h=0
        steps=[]
        for size in digits:
            delta=size if h<size else -size
            steps.append(delta)
            h+=delta
        first_cross(steps)
        words+=1
    rng=Random(1951)
    for _ in range(1500):
        depths=[]
        full=[]
        for i in range(1,rng.randrange(5,40)):
            if rng.randrange(4)==0:
                continue
            group=[32*i+rng.randrange(32) for _ in range(rng.randrange(1,13))]
            full+=group
            depths+=group[:1 if len(group)%2 else 2]
        depths.sort()
        center=rng.randrange(2)
        count=len(depths)+center
        W=rng.randrange(1,1500)
        knots=[0]+[min(t,W) for t in depths]+[W]
        h=0
        slopes=[]
        increments=[]
        for j,(a,b) in enumerate(zip(knots,knots[1:])):
            l=b-a
            q=(1 if h<l else -1) if (count-j)%2 else 0
            slopes.append(q)
            increments.append(q*l)
            h+=q*l
            need(all(not (a+32<t<b-32) for t in full),'shell coverage')
        first_cross(increments)
        signs=[v-u for u,v in zip(slopes,slopes[1:])]
        if center:
            signs.append(-slopes[-1])
        need(all(abs(y)==1 for y in signs) and abs(sum(signs))<=1,'signs')
        for a in sorted(set(knots)):
            direct=-sum(s*min(a,t) for s,t in zip(signs,depths+[W]*center))
            summed=sum(l for j,l in enumerate(increments) if knots[j+1]<=a)
            need(direct==summed,'signed potential')
            points+=1
    h,m=first_cross([2**j for j in range(80)])
    need(h==2**80-1 and m==79,'superincreasing')
    print('integer walks',words,'shell depth evaluations',points,
          'long witness cardinality',m)


def decimal(z,S):
    return f'{z//S}.{z%S:08d}'


def witness(n):
    # Heights over one projection with ratio (n-1)^3.
    H=n**3*n.bit_length()
    den=1<<40
    squares=[(j**3*den)**2 for j in range(1,n)]
    def data(t):
        a=((den+t)*H)**2
        b=((den-t)*H)**2
        return [a+y for y in squares],[b+y for y in squares]
    def fits(t):
        u,v=data(t)
        return prod(u)<=n*n*prod(v)
    lo,hi=0,den//4
    need(fits(lo) and not fits(hi),'tuning endpoints')
    while lo+1<hi:
        mid=(lo+hi)//2
        if fits(mid):
            lo=mid
        else:
            hi=mid
    need(0<lo and fits(lo) and not fits(hi),'final bracket')
    need(F(3*n,4*(n-1))+F(1,2*n)<1,'attenuation')
    need(2*(den+2*lo)*den*H**2>=((den+lo)*H)**2+squares[-1],'height')
    u,v=data(lo)
    need(all(a*d>c*b for a,b,c,d in zip(u,v,u[1:],v[1:])),'rank')
    # A marker-free slot takes the floor(n/2) smallest ratios.
    q=n//2
    p=prod(u[-q:])
    r=prod(v[-q:])
    S=10**8
    m=isqrt((p*S*S)//(r*n))
    need(m*m*r*n<=S*S*p<(m+1)**2*r*n,'floor')
    return n,lo,m,m+1


def rounded_sqrt(x,scale):
    k=isqrt((x.numerator*scale**2)//x.denominator)
    return k+int((2*k+1)**2*x.denominator<=4*x.numerator*scale**2)


def profiles(record):
    n,lo,_,_=record
    a=F(lo,1<<40)
    H=n**3*n.bit_length()
    ordinary=[F(j**3,H)**2 for j in range(1,n)]
    selected=ordinary[-(n//2):]
    points=[[],[]]
    S=10**5
    fixed=lambda k:f'{k//S}.{k%S:05d}'
    for i in range(-128,129):
        x=(1 if i>=0 else -1)*(1-F(128-abs(i),128)**2)
        t=(x+1)/2
        ab=(x-a)**2
        star=((x+1)**2+F(1,n**4))/(4+F(1,n**4))
        P=star*prod((ab+b)/((1-a)**2+b) for b in ordinary)
        G=prod((ab+b)/((1+a)**2+b) for b in selected)
        for j,y in enumerate((P,G)):
            need(0<=y<=1,'figure range')
            u=fixed((2*t.numerator*S+t.denominator)//(2*t.denominator))
            points[j].append('('+u+','+fixed(rounded_sqrt(y,S))+')')
    out=['% Figure samples. Regenerate with software/radial.py --write.']
    for name,vals in zip(('FullCurve','BareCurve'),points):
        out.append('\\def\\'+name+'{%')
        out.extend(' '.join(vals[j:j+5]) for j in range(0,len(vals),5))
        out.append('}')
    return '\n'.join(out)+'\n'


def main():
    args=ArgumentParser(description=__doc__)
    args.add_argument('--write',action='store_true',help='regenerate CSV and plot samples')
    options=args.parse_args()
    root=Path(__file__).resolve().parent.parent
    texroot=root.parent if root.name=='anc' else root
    walk()
    table=['degree,grid_index,normalized_lower,normalized_upper_open']
    S=10**8
    for n in (16,17,32,33,64,65,128,129,256,257,512,513,1024,1025):
        row=witness(n)
        a,b=decimal(row[2],S),decimal(row[3],S)
        table.append(f'{n},{row[1]},{a},{b}')
        print(n,'index',row[1],'K/sqrt(n) in ['+a+','+b+')')
        if n==32:
            curves=profiles(row)
    for dest,text in ((root/'cases'/'calibration.csv','\n'.join(table)+'\n'),
                      (texroot/'profile.tex',curves)):
        if options.write:
            dest.write_text(text,encoding='utf-8')
        need(dest.read_bytes()==text.encode('utf-8'),'stale '+dest.name)
    print('Verified 14 full-interval optima and 514 display samples.')


if __name__=='__main__':
    main()
