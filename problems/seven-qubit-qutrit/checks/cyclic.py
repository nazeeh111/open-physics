"""Integer replay of the tests in the shift eigenspaces."""
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import sys


def check(p,what):
    if not p:raise ValueError(what)


def mul(u,v):
    a,b=u;c,d=v
    return a*c-b*d,a*d+b*c


def add(u,v):
    return u[0]+v[0],u[1]+v[1]


def bar(u):
    return u[0],-u[1]


def neg(u):
    return -u[0],-u[1]


zero=(0,0)
D=10**40
S=10**15


def roots():
    # Seven powers of one primitive seventh root, within 3/D.
    a=623489801858733530525004884004239810632274730896402105365549439096853652456487284575942507326585371667058092209174543009135729255386572760834397884563700485702959840448719897781913147622929124177692868003044263555347421643563093307986319595559101595008387783040752595551060712982983414499833312364639047195462010191473551496466618022125154530486657247271512031
    b=781831482468029808708444526674057750232334518708687528980634958045091731633936441700868006890990982232261579160538014472239257045725745504586531932924842326353657335904201690592607339116767640377264480833438349947619346862625088507008095214844533396615551023239028896676359208087930069468239878570532582903240533411459543361111311027853013668829741751091495350
    n=10**360
    z=(a,b)
    check(2*b>n and a*a+b*b<4*n*n,'root location')
    t=(1,0);L=[]
    for j in range(7):
        L.append(tuple(h*D//(n**j) for h in t))
        t=mul(t,z)
    check((abs(t[0]-n**7)+abs(t[1]))*10**350<n**7,'root residual')
    return L


PHASE=roots()


def shift(x):
    return ((x<<1)&127)|(x>>6)


def orbit(x):
    out=[]
    while x not in out:
        out.append(x)
        x=shift(x)
    return out


def errors():
    # One Pauli per orbit of translations, including the identity.
    for x,z in product(range(128),repeat=2):
        if (x|z).bit_count()>2:continue
        a,b=x,z;L=[]
        for _ in range(7):
            L.append((a,b))
            a,b=shift(a),shift(b)
        if (x,z)==min(L):yield x,z


ERR=list(errors())
check(len(ERR)==31,'translation representatives')


def full_rank(A):
    # 29^2 is -1 modulo 421.
    d={}
    for r in A:
        v=[(a+29*b)%421 for a,b in r]
        for i,w in d.items():
            v=[(x-v[i]*y)%421 for x,y in zip(v,w)]
        k=next((j for j,x in enumerate(v) if x),None)
        check(k is not None,'dependent frame')
        z=pow(v[k],-1,421)
        d[k]=[x*z%421 for x in v]


class Frame:
    def __init__(self,q,data):
        w,k,(R,I)=data
        n=len(labels(q))
        check(len(w)==n and all(type(x) is int and 0<=x<=7 for x in w),'frame weights')
        check(len(set(k))==len(k) and set(k)<=set(range(n)),'frame indices')
        integer_matrix(R,n,n)
        integer_matrix(I,n,n)
        A=[list(zip(r,u)) for r,u in zip(R,I)]
        full_rank(A)
        for l,y in enumerate(w):
            check(sum(abs(A[i][l][0])+abs(A[i][l][1]) for i in range(n))<=8*S,'frame norm')
            check(all(labels(q)[i].bit_count()==y or A[i][l]==zero
                      for i in range(n)),'weight mixing')
        self.q=q
        self.bits=tuple((1<<w[j])-1 for j in k)
        self.cols=[[(i,A[i][l]) for i in range(n) if A[i][l]!=zero] for l in k]
        self.removed=n-len(k)
        check(all(w[j]==3 for j in set(range(n))-set(k)),'omitted weight')


def dressed(q,t):
    src=vectors(q.q,t.q);out={}
    for i,X in enumerate(q.cols):
        for j,Y in enumerate(t.cols):
            H={}
            for (a,r),(b,s) in product(X,Y):
                c=mul(bar(r),s)
                for e,v in src.get((a,b),{}).items():
                    H[e]=add(H.get(e,zero),mul(c,v))
            out[i,j]={e:(u//(S*S),v//(S*S)) for e,(u,v) in H.items()}
    return out


@cache
def labels(q):
    if isinstance(q,Frame):return q.bits
    return tuple(i for i in range(128)
                 if (not q or i not in (0,127)) and i==min(orbit(i)))


@cache
def items(q,t,m,plus=False):
    return [(i,j) for i in range(len(labels(q))) for j in range(len(labels(t)))
            if labels(q)[i].bit_count()+(1 if plus else -1)*labels(t)[j].bit_count()==m]


@cache
def vectors(q,t):
    if isinstance(q,Frame):return dressed(q,t)
    A={x:(i,h) for i,b in enumerate(labels(q)) for h,x in enumerate(orbit(b))}
    B={x:(i,h) for i,b in enumerate(labels(t)) for h,x in enumerate(orbit(b))}
    H={}
    for u,v in ERR:
        for x,(j,b) in B.items():
            if x^u not in A:continue
            i,a=A[x^u]
            r=PHASE[(q*a-t*b)%7]
            if (x&v).bit_count()%2:r=neg(r)
            y=H.setdefault((i,j),{})
            y[u,v]=add(y.get((u,v),zero),r)
    return H


def dot(X,Y):
    a=b=0
    if len(X)>len(Y):return bar(dot(Y,X))
    for k,(u,v) in X.items():
        if k in Y:
            w,z=Y[k]
            a+=u*w+v*z
            b+=v*w-u*z
    return a,b


@cache
def gram(A,B,m):
    H=vectors(*A);G=vectors(*B)
    return [[dot(H.get(i,{}),G.get(j,{})) for j in items(*B,m)]
            for i in items(*A,m)]


def positive(rows,where):
    """A lower Hermitian bound for each consecutive Schur complement."""
    n=len(rows)
    for j in range(n):
        a,b=rows[j][j]
        check(b==0 and a>0,('positive pivot',where,j,a,b))
        for r in range(j+1,n):
            R=rows[r];x,y=R[j]
            for c in range(j+1,r+1):
                w,z=rows[c][j]
                u,v=R[c]
                R[c]=(u-(x*w+y*z)//a,v-(y*w-x*z)//a)
            R[r]=(R[r][0]-2*n,0)


def integer_matrix(A,n,m):
    check(len(A)==n and all(len(r)==m and all(type(v) is int for v in r)
                           for r in A),'matrix format')
    return A


def decode(T,r):
    check(len(T)==r*(r+1)//2 and all(type(a) is int for a in T),'real symmetric data')
    return [[T[max(i,j)*(max(i,j)+1)//2+min(i,j)] for j in range(r)] for i in range(r)]


try:
    from math import sumprod
except ImportError:
    def sumprod(x,y):
        return sum(a*b for a,b in zip(x,y))


def sandwich(X,A,Y):
    # X and Y are pairs of real matrices. A is real.
    R,I=X;U,V=Y
    L=list(zip(*A))
    P=[[sumprod(r,l) for l in L] for r in R]
    Q=[[sumprod(r,l) for l in L] for r in I]
    return [[(sumprod(p,u)+sumprod(q,v),sumprod(q,u)-sumprod(p,v))
             for u,v in zip(U,V)] for p,q in zip(P,Q)]


def witness(L,encoded,book,name):
    # The following is only an encoding for integers. All definiteness
    # and linear identities are checked after expansion.
    t=len(L)
    if book is None:
        check(len(encoded)==15,'charge list')
    else:
        data=[book[str(i)+str(j)] for i,j in L]
        mult=[h[0] for h in data]
        check(len(encoded)==8 and all(len(s)==8 and all(type(n) is int and n>=0 for n in s)
                                     for s in mult),'block sizes')
        T=[decode(V,sum(s[j] for s in mult)) for j,V in enumerate(encoded)]
    W={(u,v):{} for u in range(t) for v in range(t)}
    for m in range(-7,8):
        pairs=[items(*A,m) for A in L]
        if book is None:
            indices=[(i,r) for i,B in enumerate(pairs) for r in B]
            H=decode(encoded[7+m],len(indices))
            for i,(u,r) in enumerate(indices):
                for j,(v,s) in enumerate(indices):
                    W[u,v][r,s]=(H[i][j]*S*S,0)
        else:
            R=[];ranges=[]
            for i,F in enumerate(pairs):
                n=len(F)
                ids=[(j,h) for j in range(abs(m),8) for h in
                     range(sum(s[j] for s in mult[:i]),sum(s[j] for s in mult[:i+1]))]
                check(n==len(ids),'column count')
                ranges.append(ids)
                if n:
                    a,b=data[i][1][str(m)]
                    R.append((integer_matrix(a,n,n),integer_matrix(b,n,n)))
                else:R.append(([],[]))
            for u in range(t):
                for v in range(u+1):
                    if not pairs[u] or not pairs[v]:continue
                    A=[[T[j][a][b] if j==k else 0 for k,b in ranges[v]] for j,a in ranges[u]]
                    B=sandwich(R[u],A,R[v])
                    for i,r in enumerate(pairs[u]):
                        for h,s in enumerate(pairs[v]):
                            W[u,v][r,s]=B[i][h]
                            if u!=v:W[v,u][s,r]=bar(B[i][h])
                            else:check(B[i][h]==bar(B[h][i]),'Hermitian diagonal')
        allrows=[]
        # For the joint matrix take the two differences from slot 0.
        # Each separate matrix uses the corresponding off-diagonal test.
        for u,X in enumerate(pairs):
            for i,r in enumerate(X):
                row=[]
                for v in range(u+1):
                    k=1 if t==1 else ((2 if u==0 else 1) if u==v else (-1 if v==0 else 0))
                    G=gram(L[u],L[v],m) if k and abs(m)<=2 else None
                    for j,s in enumerate(pairs[v]):
                        if u==v and j>i:break
                        a,b=G[i][j] if G else zero
                        x,y=W[u,v][r,s]
                        c=10**12*k
                        tax=10**66 if u==v and i==j else 0
                        row.append((c*a-x*10**35-tax,c*b-y*10**35))
                allrows.append(row)
        positive(allrows,(name,'domination',m))
    return W


def replay(q,data,book,frames=None):
    Q=list(map(int,q))
    if frames is not None:
        check(len(frames)==3 and book is None,'gauge format')
        Q=[Frame(a,b) for a,b in zip(Q,frames)]
        check([z.removed for z in Q]==[1,0,0],'one omitted coordinate')
    joint=witness(list(zip(Q,Q)),data[0],book,q+' joint')
    for i,z in enumerate(Q):
        A=joint[i,i]
        for j in range(15):
            L=[[(a,b)] if a==b else [(a,b),(b,a)]
               for a,b in items(z,z,j,True) if a<=b]
            R=[]
            for h,U in enumerate(L):
                row=[]
                for V in L[:h+1]:
                    u=zero
                    for (a,b),(c,d) in product(U,V):
                        u=add(u,A[(a,d),(c,b)])
                    row.append(u)
                R.append(row)
            positive(R,(q,'symmetric',i,j))
    for idx,(i,h) in enumerate(((0,1),(0,2),(1,2)),1):
        A=joint[i,h];B=witness([(Q[i],Q[h])],data[idx],book,q+' '+str(idx))[0,0]
        for j in range(15):
            L=items(Q[i],Q[h],j,True);R=[]
            for t,(a,b) in enumerate(L):
                R.append([add(B[(a,d),(c,b)],
                    add(A[(a,c),(d,b)],bar(A[(c,a),(b,d)]))) for c,d in L[:t+1]])
            positive(R,(q,'pair',idx,j))
    print('Verified shift spectrum',q,flush=True)


def reps():
    return [''.join(map(str,Q)) for Q in combinations_with_replacement(range(7),3)
            if Q==min(tuple(sorted(i*v%7 for v in Q)) for i in range(1,7))]


def catalog():
    root=Path(__file__).resolve().parent
    bycase={}
    for name in ('shift','gauge013','gauge016','gauge123'):
        src=json.loads((root/(name+'.json')).read_text())
        check(src['scale']==S,'scale')
        if name=='shift':
            raw=[(c,(v,src['bases'],None)) for c,v in src['proof']]
        else:
            check(src['label']==name[5:],'spectrum label')
            raw=[(src['label'],(src['proof'],None,src['bases']))]
        for q,a in raw:
            check(q not in bycase and len(a[0])==4,'witness count')
            bycase[q]=a
    check(sorted(bycase)==reps(),'incomplete cyclic coverage')
    return bycase


def run(cases=()):
    data=catalog()
    for q in cases or sorted(data):
        replay(q,*data[q])
    if not cases:print('All 16 shift spectra excluded.')


if __name__=='__main__':run(sys.argv[1:])
