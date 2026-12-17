"""Exact controls for sign and orientation in the two affine bounds."""
from pathlib import Path
from runpy import run_path
if not __debug__: raise ValueError("Enable assertions")
lib=run_path(str(Path(__file__).with_name("alternate.py")))
D,S,U,UD,UDD,disk,value,ceil,rows=(lib[name] for name in
         ("D","S","U","UD","UDD","disk","value","ceil","rows"))

def bounds(j,side,x,y,change=""):
    p,q,w,P,L,mu,sq=rows[j-1][side]
    x=x*D//16
    y=y*D//16
    if change=="wrong_P": P=rows[j-1][1-side][3]
    if change=="wrong_L": L=rows[j-1][1-side][4]
    l,h=disk(abs(x),abs(y))
    a,A,_,_=value(x,P)
    b,B,_,_=value(y,L)
    v=(D*w-p*x-q*y)*UD-mu*y*y*UDD//2
    l,h=l*S+v+a-B,h*S+v+A-b
    for i,n,d in sq:
        if change=="wrong_sign": i=-i
        s=n*(100*y-i*x)**2
        l+=s//d
        h+=ceil(s,d)
    return l,h

def control(j,side,x,y,change):
    l,_=bounds(j,side,x,y)
    _,h=bounds(j,side,x,y,change)
    assert l>0>h
    print(j,side,x,y,change,"in 10^-9 nats: valid slack >=",l*10**9//(S*U),
          "mutated slack <=",ceil(h*10**9,S*U))

control(8,0,5,-14,"wrong_sign")

control(6,1,16,0,"wrong_P")
control(6,1,3,15,"wrong_L")
