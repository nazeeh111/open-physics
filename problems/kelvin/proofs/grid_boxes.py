"""Verify every point of the frequency domain outside a ball by integer inequalities."""
from grid import *
TARGET=210  # thousandths
D=84        # 1000 (π/2)^2(1+2p) / 8^2, rounded up
def certify(z):
    # One ordered lower corner. Include the entire box, irrespective of the
    # ordering of its other vertices. Coordinates have dyadic common denominator n.
    cell={(i,j,k):schedule((z[0]+i,z[1]+j,z[2]+k)) for i,j,k in flips}
    def walk(x,y,w,n):
        if 100*((x+1+z[0]*n)**2+(y+1+z[1]*n)**2+(w+1+z[2]*n)**2)<81*(GRID*n)**2:return 1,n
        v=[x,y,w]
        # Trilinear interpolation is a convex average of subbox vertex values.
        # The three scalar cost maxima use the vertex closest to 1/2 or 1/2.
        hh=3 if n==1 else sum(max(a*(n-a),(a+1)*(n-a-1)) for a in v)
        penalty=D*hh*n if n>1 else 3*D//4
        cost=(37+TARGET)*n**3+penalty
        ok=True
        for i,j,k in flips:
            a,b,c=x+i,y+j,w+k
            t=sum(m*(a if l else n-a)*(b if r else n-b)*(c if s else n-c) for (l,r,s),m in cell.items())
            if t<cost:ok=False;break
        if ok:return 1,n
        assert n<1024,(z,v,n)
        sub=[walk(2*x+i,2*y+j,2*w+k,2*n) for i,j,k in flips]
        return sum(r[0] for r in sub),max(r[1] for r in sub)
    return walk(0,0,0,1)
def check_grid():
    assert GRID==8 and TARGET>0 and D%4==0
    assert Q(1000,GRID**2)*(1+2*Q(58,100))*Q(11,7)**2<D
    assert Q(6)*Q(102,100)**2<8
    seen=set();box=[]
    for z in combinations_with_replacement(range(GRID),3):
        if 100*sum((a+1)**2 for a in z)<81*GRID**2:continue
        seen.update(tuple(sorted(a+b for a,b in zip(z,c))) for c in flips)
        box.append(certify(z))
    assert seen==set(nodes())
    print('covered',len(box),'ordered cubes',len(seen),'distinct nodes',sum(n for n,h in box),'terminal subcubes')
    print('largest local denominator',max(h for n,h in box),'outer radius 0.9, price 0.58, mass lower bound',TARGET,'thousandths')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check_grid()

