"""Independent exact checks of the sparse grouping and cyclic estimates.
Usage: python3 -BSO regroup.py
No external packages. All correctness checks are explicit under -O.
"""
from collections import Counter, defaultdict
from fractions import Fraction as R
from itertools import product, combinations
from math import gcd
from random import Random

out = Counter()
rng = Random(227393)

def ok(a):
    if not a:
        raise ArithmeticError('failed independent check')

def word(sizes):
    g,m = len(sizes),min(sizes)
    w=[]
    for j in range(m):
        for i in range(g):
            w.append(i)
            l=(i-g//2)%g
            t=sizes[l]-m
            if (j+1)*t//m > j*t//m:
                w.append(l)
    return w

def words():
    for g in range(1,8):
        for m in range(1,4):
            for v in product(range(m,2*m+1),repeat=g):
                if min(v)!=m: continue
                w=word(v)
                n=len(w)
                ok(sum(v)==n)
                count=[0]*g
                last=[-g]*g
                for t,x in enumerate(w):
                    ok(t-last[x]>=g//2)
                    last[x]=t
                    count[x]+=1
                    for j in range(g):
                        ok(abs(n*count[j]-(t+1)*v[j])<=4*n)
                ok(tuple(count)==v)
                out['words checked']+=1

def mon(x,y):
    return 1,x,y,x*x,x*y,y*y

def direction(cols):
    # Exactly six monomial constraints, seven adjustable points.
    a=[list(map(R,r)) for r in zip(*cols)]
    top=0
    pivots=[]
    for j in range(7):
        h=next((i for i in range(top,6) if a[i][j]),None)
        if h is None:continue
        a[h],a[top]=a[top],a[h]
        a[top]=[t/a[top][j] for t in a[top]]
        for i in range(6):
            if i!=top and a[i][j]:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[top])]
        pivots.append(j)
        top+=1
    free=next(i for i in range(7) if i not in pivots)
    d=[R(0)]*7
    d[free]=R(1)
    for i,c in enumerate(pivots):
        d[c]=-a[i][free]
    ok(all(not sum(x*y for x,y in zip(d,col)) for col in zip(*cols)))
    return d

def chart(z):
    x,y=z
    d=x*x+y*y
    if d<=10000:
        return 0,(x+128)/256,y/256
    return 1,(1+x/d)/2,y/d/2

def partition(z, sizes):
    n=len(z)
    g=len(sizes)
    points=list(map(chart,z))
    paths=[]
    for i in range(64):
        paths.append([(c,int(x*2**i),int(y*2**i)) for c,x,y in points])
        if len(set(paths[-1]))==len(set(points)):break
    else: raise ArithmeticError('need deeper chart')
    moment=[mon(x,y) for c,x,y in points]
    mark=[]
    for h,(x,v) in enumerate(z):
        if points[h][0]==0 and 2*sum(2*abs(xx-x)<=3*v and vv<=v for xx,vv in z)<g:
            mark.append(h)
    rng.shuffle(mark)
    mark.sort(key=lambda i:z[i][0])
    table=dict(zip(mark,word(sizes)))
    avail=Counter(sizes)
    used=Counter(table.values())
    resid={i:n0-used[i] for i,n0 in enumerate(sizes) if n0>used[i]}
    out['marked labels']+=len(table)
    out['nonempty suffixes']+=int(len(table)<n)
    out['zero residual colors with nonempty suffix']+=int(len(table)<n and len(resid)<g)
    def split(labels, colors):
        total=len(labels)
        ok(total==sum(resid[i] for i in colors))
        if not colors:return
        if len(colors)==1:
            for i in labels:table[i]=colors[0]
            return
        order=sorted(colors,key=lambda i:resid[i],reverse=True)
        j=0
        target=0
        while 3*target<total:
            target+=resid[order[j]]
            j+=1
        weights={i:R(target,total) for i in labels}
        for path in reversed(paths):
            cells=defaultdict(list)
            for i,w in weights.items():
                if 0<w<1:cells[path[i]].append(i)
            for occupied in cells.values():
                while len(occupied)>6:
                    active=occupied[-7:]
                    d=direction([moment[i] for i in active])
                    step=min((int(a>0)-weights[i])/a for i,a in zip(active,d) if a)
                    for i,a in zip(active,d):
                        weights[i]+=step*a
                        ok(0<=weights[i]<=1)
                    occupied=[i for i in occupied if 0<weights[i]<1]
                    out['exact null moves']+=1
        ok(sum(weights.values())==target)
        ones=[i for i,w in weights.items() if w==1]
        rem=[i for i,w in weights.items() if 0<w<1]
        rng.shuffle(rem)
        ones+=rem[:target-len(ones)]
        Rset=set(ones)
        split(ones,order[:j])
        split([i for i in labels if i not in Rset],order[j:])
    split([i for i in range(n) if i not in table],list(resid))
    ok([Counter(table.values())[i] for i in range(g)]==sizes)
    # Independent moment verifier in the actual normalized coordinates.
    # Test all occupied squares through the first level separating positions.
    for step,level in enumerate(paths):
        cell=defaultdict(list)
        for i,q in enumerate(level): cell[q].append(i)
        for (c,x,y),group in cell.items():
            for coeff in zip(*(mon(points[i][1]*2**step-x,points[i][2]*2**step-y) for i in group)):
                sums=defaultdict(R)
                for i,s in zip(group,coeff):sums[table[i]]+=s
                allv=sum(coeff)
                for i in range(g):
                    ok(abs(n*sums[i]-sizes[i]*allv)<=40*n)
                    out['dyadic moment inequalities']+=1
    for a,b in combinations(mark,2):
        if table[a]==table[b]:
            ok(4*abs(z[a][0]-z[b][0])>3*(z[a][1]+z[b][1]))
            out['strict interval separations']+=1
    # For each pair, certify at least ceil(g/2) witnesses throughout [0,1].
    for i,j in combinations(range(n),2):
        if table[i]!=table[j]:continue
        if any((max(0,-z[h][0],z[h][0]-1)**2+z[h][1]**2)>1 for h in (i,j)):continue
        r=0
        for w in z:
            if dominates(z[i],z[j],w):r+=1
            if 2*r>=g:break
        ok(2*r>=g)
        out['same-color pairs certified on the continuum']+=1

def dominates(z1,z2,z):
    # Verify |x-z|² - 4 max(|x-z1|²,|x-z2|²) <= 0 identically on [0,1].
    # The switch of the farther root is linear. Each piece is concave quadratic.
    r,s=z
    for (u,v),(a,b) in ((z1,z2),(z2,z1)):
        L,U=R(0),R(1)
        intercept=a*a+b*b-u*u-v*v
        slope=2*(a-u)
        if slope>0:L=max(L,intercept/slope)
        elif slope<0:U=min(U,intercept/slope)
        elif intercept>0:continue
        if L>U:continue
        x=max(L,min(U,(8*u-2*r)/6))
        if (x-r)**2+s*s>4*((x-u)**2+v*v):return False
    return True

def inputs():
    for sizes in ([4,4,4,4,6,6,8,8],[8,9,7,10,8,6],[2,2,2,3,3,3,4],[1,1,1,1,1,1],[1,1,2,2,2,2,2],[2,3],[40],[12]*9):
        n=sum(sizes)
        for style in range(4):
            rows=[]
            for i in range(n):
                if style==0:
                    # Real points with repeated labels.
                    rows.append((R(i if i%9 else 0,n),R(0)))
                elif style==1:
                    rows.append((R(rng.randrange(-100,1100),1024),
                                 R(rng.randrange(128),1024)))
                elif style==2:
                    if i%4==0:
                        rows.append((R(101+i),R(101*i)))
                    else:
                        rows.append((R(i%5,4),R((i%3)**2,64)))
                else:
                    rows.append((R(i if i<n-2 else n,n),R(0)))
            partition(rows,list(sizes))
            out['input lists']+=1

def cyclic():
    for b in range(2,13):
        best={}
        worst={}
        for marked in product([0,1],repeat=b):
            p=sum(marked)
            sums=[0]
            for bit in marked:sums.append(sums[-1]+b*bit-p)
            width=max(sums)-min(sums)
            # The extreme normalized monotone profiles are steps.
            val=[sum((b*bit-p) for bit in marked[j:]) for j in range(b+1)]
            ok(val==[-x for x in sums])
            ok(max(val)-min(val)==width<=p*(b-p))
            best[p]=min(best.get(p,width),width)
            worst[p]=max(worst.get(p,width),width)
            out['cyclic words']+=1
        for p in range(b+1):
            ok(worst[p]==p*(b-p) and best[p]==b-gcd(b,p))
            out['sharp cyclic minimum and maximum']+=1
    ok(R(23,3)>R(11,4)**2)
    # e <= 1+1+1/2+1/6 * (1+1/4+1/4²+...) < 11/4
    ok(2+R(1,2)+R(1,6)*R(4,3)<R(11,4))

def collision():
    # Sorted projection labels in decreasing order. Swapping colors into the
    # first 3 positions forces a collision in a 2-packet group at q=2.
    for g in range(3,22):
        labels=list(range(g))*4
        for a in (1,2):
            labels[a],labels[a*g]=labels[a*g],labels[a]
        for i in range(g):
            pref=[0]
            for c in labels:pref.append(pref[-1]+g*(c==i)-1)
            ok(pref[-1]==0 and max(pref)-min(pref)<=3*g)
        first=[i for i,x in enumerate(labels) if x==0]
        ok(first[:3]==[0,1,2] and len(first)==4)
        for j in first[1:]:
            groups=[{0,j},set(first)-{0,j}]
            ok(any(max(ii)<=2 for ii in groups))
            out['adversarial grouped choices']+=1

if __name__=='__main__':
    cyclic()
    collision()
    inputs()
    words()
    for name,num in out.items():
        print(name,num)
