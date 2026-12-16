"""Check quotient-component sheet matching and closed-label controls.

Plaquette words are kept formal, so equality means that evaluation agrees
for arbitrary noncommutative matrices and arbitrary local positive weights.
"""
from collections import Counter
from itertools import combinations,product

ell=512
pairs=tuple(combinations(range(4),2))

def step(x,i,r=1):
    return tuple(y+(r if j==i else 0) for j,y in enumerate(x))

def proj(x):
    return tuple(z%ell for z in x)

def move(x,i,r,k,connected):
    sh,t,y,z,w=x
    v=list((t,y,z,w))
    v[i]+=r
    if i==0 and connected:
        sh=(sh+v[0]//ell)%k
    return (sh,*proj(v))

def embed(x,sh,k,connected,naive=False):
    d=(x[0]//ell) if connected and not naive else 0
    return ((sh+d)%k,*proj(x))

def edges(x,i,j,movef):
    return ((x,i),(movef(x,i,1),j),(movef(x,j,1),i),(x,j))

def based_faces(e,movef):
    x,i=e
    for j in range(4):
        if i==j: continue
        v,w=sorted((i,j))
        yield (x,v,w)
        yield (movef(x,j,-1),v,w)

def check(k,offset,axis):
    r=(offset,0,0,0)
    s=(offset+1,0,0,0)
    def terms(connected,naive=False):
        mf=lambda x,i,p:move(x,i,p,k,connected)
        lift=lambda x,a:embed(x,a,k,connected,naive)
        # Distinct formal local labels. A single projected component
        # may involve every sheet at once.
        reps,active,cent={},{},set()
        for a in range(k):
            reps[lift(r,a),0]=("R",a)
            reps[lift(s,a),axis]=("S",a)
            active[lift(r,a),0,axis]=("B",a)
            cent.add((lift(s,a),axis))
        faces=set(active)
        for e in list(reps)+list(cent):
            faces.update(based_faces(e,mf))
        # Anonymous noise variables indexed by local sheet and link.
        # Their occurrence lists specify the exact shared integrals.
        local={}
        for dx,dy,dz,dw in product(range(-1,3),range(-1,2),range(-1,2),range(-1,2)):
            x=(offset+dx,dy,dz,dw)
            for a in range(k):
                local[lift(x,a)]=a
        word=Counter()
        for f in faces:
            x,i,j=f
            e=edges(x,i,j,mf)
            eta=sum(v in cent for v in e)%2
            entries=tuple((v[1:],d,reps.get((v,d)),local[v] if f in active else None)
                          for v,d in e)
            word[(x[1:],i,j,entries,eta,active.get(f))]+=1
        supp={x[1:] for x,i in reps}
        supp.update(x[1:] for x,i,j in faces
                    if sum(v in cent for v in edges(x,i,j,mf))%2)
        assert 0<len(supp)<ell/40
        return word
    serial=terms(False)
    assert serial==terms(True)
    return serial!=terms(True,True)

bad=total=0
for k,offset,axis in product(range(2,7),range(-3,3),range(1,4)):
    bad+=check(k,offset,axis)
    total+=1
assert bad>0
print("formal local word checks",total,"wrong sheet controls",bad)

# A pair of disjoint large components need only sum to an exact cochain.
# On a periodic two-torus the top degree test is the total period modulo 2.
# Pull back to the four-torus by ignoring the last two coordinates.
count=0
for n in range(12,32,2):
    for width in range(5,n-4):
        c=lambda t: int(0<t%n<=width)
        delta=lambda t:(c(t+1)-c(t))%2
        assert [t for t in range(n) if delta(t)]==[0,width]
        assert sum(delta(t) for t in range(n))%2==0
        assert delta(0)%2==delta(width)%2==1
        count+=1
print("exact pairs of separately nonexact components",count)
