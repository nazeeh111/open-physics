"""Rational integration over three polygon covers for a transverse flux estimate."""
from fractions import Fraction as Q
from math import comb
def value(triple):return sum(Q(float.fromhex(s)) for s in triple)
a,b,s=map(value,[
 ('0x1.47a0850346fc9p-1','-0x1.d8cbf7e22e3a5p-55','-0x1.12ffff70555a4p-109','-0x1.09a80989181dap-163'),
 ('0x1.2bf90787901f2p-2','-0x1.59f7bf30d20b1p-58','0x1.05c63fc3c91dep-117','0x1.7a47f30278900p-173'),
 ('0x1.a1d664e25746bp-2','-0x1.73ae0704e47c4p-56','0x1.2dc4a5ae62630p-110','0x1.4227b875ee8dep-164')])
A=(Q(),b,a);B=(a,Q(),b);U=(s,s,s);D=(Q(),Q(1,2),Q(1))
def m(p):x,y,z=p;return x,-y,z
def o(p):x,y,z=p;return 1-z,1-y,1-x
def j(p):x,y,z=p;return x,y,2-z
cycles=((A,U,B,m(U),m(A)),(D,A,U,o(U),o(A)),(m(A),A,D,j(A),j(m(A)),m(D)))
def proj(f,p):
    x,y,z=p
    return (((z-2*x)/5,y,(x+2*z)/5),((z-x)/2,(Q(3,2)-x-y-z)/3,(-x+2*y-z)/6),(y,z-1,x))[f]
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])
def pairs(v):return zip(v,v[1:]+v[:1])
def half(tri):
    # Clip at v=0. Projected F2 is symmetric about that line.
    p=[]
    for (x,y),(a,b) in pairs(tri):
        if y>=0:p.append((x,y))
        if b*y<0:p.append(((x*b-y*a)/(b-y),Q()))
    for i in range(1,len(p)-1):yield p[0],p[i],p[i+1]
def ipower(vals,n):
    x,y,z=vals
    return sum(x**i*y**j*z**(n-i-j) for i in range(n+1) for j in range(n-i+1))/comb(n+2,2)
def region(f):
    g,h=((5,1),(2,3),(1,1))[f]
    poly=[proj(f,p)[:2] for p in cycles[f]]
    heights={proj(f,p)[:2]:proj(f,p)[2] for p in cycles[f]}
    if cross(*poly[:3])<0:poly=poly[::-1]
    # A single tangent cone outside each chord, with the square roots rounded up.
    scale=[Q(117,10000),Q(107,10000),Q(65,1000)][f]
    assert g*h*scale**2 >= (Q(26 if f<2 else 65,1000))**2
    for p,q in pairs(poly):
        assert all(cross(p,q,r)>=0 for r in poly)
        x,y=p;u,v=q
        length2=g*(u-x)**2+h*(v-y)**2
        # Projected arclength no larger than 1.002 times projected chord.
        if f==0:
            surplus=(heights[p]+heights[q]-2*Q(230,1000))
            assert surplus>0 and 5*surplus**2 > Q(11,100)**2*Q(1002,1000)**2*length2
        if f==1:
            surplus=2*Q(23,1000)-abs(heights[p]+heights[q])
            assert surplus>0 and 6*surplus**2 > Q(175,1000)**2*Q(1002,1000)**2*length2
        r=((x+u)/2+h*(v-y)*scale,(y+v)/2-g*(u-x)*scale)
        inside=(x+u-r[0],y+v-r[1])
        assert all(cross(a,b,inside)>=0 for a,b in pairs(poly))
        yield p,q,r
    for i in range(1,len(poly)-1):yield poly[0],poly[i],poly[i+1]
def terms(f,tri):
    # Estimate on the comparison geometry, before adding position error.
    if f==0:
        for x,y in tri:
            assert abs(x+2*Q(36,100)-1)<=1-x-2*Q(23,100)
        return [(tuple(y for x,y in tri),1),(tuple(1-x-2*Q(23,100) for x,y in tri),1)]
    if f==1:
        # Paired fourth and second powers are nondecreasing in magnitude of signed offset.
        return [(tuple(Q(1,2)+z*(y+Q(46,1000)) for x,y in tri),1) for z in (1,-1)]+[
            (tuple(x-Q(1,2)+z*(y+Q(23,1000)) for x,y in tri),1) for z in (1,-1)]
    return [([x for x,y in tri],1),([y for x,y in tri],1)]
def moments(f):
    r=[Q(0)]*3
    radius=Q()
    for triangle in region(f):
        for t in (half(triangle) if f==1 else [triangle]):
            area=abs(cross(*t))/2
            for val,num in terms(f,t):
                radius=max(radius,*map(abs,val))
                for l in range(3):
                    r[l]+=num*area*ipower(val,2*l)
    g=[5,6,1][f];slope=[Q(11,100),Q(175,1000),Q(0)][f]
    factor=[Q(2251,1000),Q(2487,1000),Q(1)][f]
    assert factor**2>=g*(1+slope**2)
    print('F'+str(f+1),'radius and integrals below in millionths',*[int(x*10**6)+1 for x in [radius]+[e*factor for e in r]])
    assert radius<Q(769,1000)
    return [x*factor for x in r]
def all_cells():
    # On F1 the comparison graph height in physical units is at most
    # .573 + .11 * (.600/2 + .4), using the distance to the boundary.
    for p,q in pairs(cycles[0]):
        x,y,h=proj(0,p);u,v,_=proj(0,q)
        assert 5*h*h<Q(573,1000)**2
        assert Q(1002,1000)**2*(5*(u-x)**2+(v-y)**2)<Q(6,10)**2
    assert 3*Q(4,10)**2>Q(439,1000)
    assert (Q(573,1000)+Q(11,100)*Q(7,10))**2<5*Q(295,1000)**2
    a0=a1=a2=Q()
    for tri in region(0):
        w=abs(cross(*tri))/2*Q(2251,1000)
        a0+=4*w*(5*ipower([x for x,y in tri],2)+ipower([y for x,y in tri],2)+5*Q(295,1000)**2)
        t=[2*x+Q(205,1000) for x,y in tri]
        a1+=4*w*(ipower(t,2)+Q(13,100)*ipower([abs(q) for q in t],1)+Q(65,1000)**2)
    for tri in region(1):
        w=abs(cross(*tri))/2*Q(2487,1000)
        t=[x+y for x,y in tri]
        a2+=8*w*(ipower(t,2)+Q(46,1000)*ipower([abs(q) for q in t],1)+Q(23,1000)**2)
    # Axial faces have coordinate exactly one half.
    for name,u in [('Z12',a0),('Z14 axial',a1+a2+Q(277,1000))]:
        value=(u+Q(4,10**5)*3*8)*(1+Q(3,10**6))
        assert value<1
        print(name,'surface second moment below',int(value*10**6)+1,'millionths')
    # Total squared jump of the site coordinate. Each orbit is cubic.
    d=(24*(Q(5,4)*Q(4381,10000)+Q(3,2)*Q(3053,10000))+6*Q(553,1000))/3
    assert 64/(Q(71,10)*d)>Q(98,100)
    print('longitudinal projection prefactor above 0.98')


def check():
    # Trigonometric padding for the cone and arc estimates.
    z=Q(1,20);alpha=Q(245,100)*z
    assert Q(1002,1000)*(1-z*z/2)>1
    assert z/(1-z*z/2)<Q(52,1000) and alpha/(1-alpha*alpha/2)<Q(13,100)
    assert Q(245,100)**2>6
    p,q,r=map(moments,range(3))
    for i in (1,2):
        bound=(2*p[i]+4*q[i]+2*r[i]+Q(4,10**5)*(2*i)*8)*(1+Q(3,10**6))
        assert bound<[0,Q(92,100),Q(248,1000)][i]
        print('d',2*i,'below',int(bound*10**6)+1,'millionths')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check()
    all_cells()

