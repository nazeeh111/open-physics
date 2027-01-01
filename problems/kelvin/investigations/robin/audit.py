#!/usr/bin/env python3
"""Independent scalar checks and exact rational tests for the interval primitives."""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from random import Random
from subprocess import run

from check import REF, HERE, RAW, pinned, dy, modes, executable

if not __debug__:
    raise RuntimeError("assertions required")


def scalars(surrogate,bulk):
    data=pinned(surrogate)
    a,b,s=map(modes.dyadic,data["jet_qd4_hex"][:3])
    sq=s*s+(s-b)**2+(s-a)**2
    h=F(3,2)-a-b
    assert F(".48")**2 < sq < F(".484")**2
    # The normalized chord is within .056 of (4,1,-2)/sqrt(21).
    dot=4*s+s-b-2*(s-a)
    assert dot>0 and dot**2 > 21*sq*(1-F(".056")**2/2)**2
    t=F(".11")
    assert 2*t*t/F(".6") < 1-(1-F(".203")**2/2)**2
    assert F(".484") < F(".505")*(1-(F(".203")+F(".056"))**2/2)
    # Bound cos(arccos(.4)-2 atan(.11)) using sqrt(.84)<.917.
    assert F(".917")**2>F(".84")
    assert F(".4")*(1-t*t)+2*F(".917")*t<F(".6")*(1+t*t)
    assert F(".28")<b and b*b*(1+5*(t/(2-t))**2)<F(".30")**2
    y=F(".175")
    assert F("1.415")**2>2 and F("1.732")**2<3
    z=(F("1.415")+y)/(F("1.732")-y)
    assert h**2>3*F(".28")**2
    assert (1+y*y)*(1+z*z)*h*h/3<F(".51")**2
    assert max(1/b**2,2/h**2,1/sq)<F("3.5")**2
    v=F(".51")
    assert 3*v*v*(1+v*F("3.5"))*(1+4*F("1e-5"))**2<F("2.2")
    if bulk:
        blob=bulk.read_bytes()
        assert sha256(blob).hexdigest()=="0c46e5d6aabd46614c5e718fbf1e7e2b7926b4a54f9b23042e37d78f8f444996"
        fields=json.loads(blob,parse_float=F)["faces"]
        for f,t,h in [("F1",".11",".149"),("F2",".175",".225")]:
            x=fields[f]["upper"]
            assert x["p"]<F(t) and x["d^.36_Hess"]<F(h)
            assert x["d^1.36_D3"]<F(".11") and x["d^2.36_D4"]<F(".243")
        print("Confirmed reported scalar ceilings in the pinned bulk file. Their proofs remain separate.")
    print("Exact chord, angle, speed and parameter remainder inequalities passed.")


HARNESS=r'''
#include "fixed.hpp"
void emit(Z z){
    if(z<0){std::cout<<'-';z=-z;}
    if(z>=10)emit(z/10);
    std::cout<<int(z%10);
}
void print(I q){emit(q.a);std::cout<<" ";emit(q.b);std::cout<<" ";}
int main(){
    init_constants();
    int n;std::cin>>n;
    for(int j=0;j<n;j++){
        I x=readI(),y=readI();
        print(x+y);print(x-y);print(x*y);print(x/y);
        auto a=absI(y);
        print(root(a)); print(logI(a));print(expI(x));print(atanI(x));
        auto [s,c]=sc(x);print(s);print(c);std::cout<<"\n";
    }
}
'''


def elementary(v):
    # Independent 80-digit evaluation at endpoints, for regression testing only.
    x=D(v.numerator)/D(v.denominator)
    s,z=x,D(1)
    a,b=s,z
    for i in range(1,120):
        a*= -x*x/((2*i)*(2*i+1))
        b*= -x*x/((2*i)*(2*i-1))
        s+=a
        z+=b
    t=x
    for _ in range(6):
        t/=1+(1+t*t).sqrt()
    p=D()
    for k in range(40,-1,-1):
        p=1/D(2*k+1)-p*t*t
    return x.exp(),64*t*p,s,z


def arithmetic():
    q=1<<80
    rng=Random(20270101)
    rows=[]
    for i in range(360):
        a=rng.randrange(-10*q,10*q)
        b=a+rng.choice([0,1,q//200,q//2])
        c=rng.randrange(1,q)*4+1
        if i%11==0:
            c=rng.choice([q//50000,q//200, q,2*q, 100*q])
        d=c+rng.choice([0,1,c//100,c//2])
        if i%2:
            c,d=-d,-c
        rows.append((a,b,c,d))
    payload=" ".join(dy(x,1) for x in modes.constants()[:3])+" "+str(len(rows))+"\n"
    payload+="\n".join(" ".join(map(str,r)) for r in rows)+"\n"
    with executable() as exe:
        run(["c++","-I",str(HERE),"-std=c++17","-O1","-x","c++","-","-o",str(exe)],
            text=True,input=HARNESS,check=True)
        result=run([str(exe)],input=payload,capture_output=True,text=True,check=True)
    with localcontext() as ctx:
        ctx.prec=80
        for args,record in zip(rows,result.stdout.splitlines(),strict=True):
            a,b,c,d=[F(x,q) for x in args]
            w=[F(int(x),q) for x in record.split()]
            assert len(w)==20
            for x in (a,b):
                r=elementary(x)
                for y in (c,d):
                    v=abs(D(y.numerator)/D(y.denominator))
                    exact=[x+y,x-y,x*y,x/y,v.sqrt(),v.ln(),*r]
                    for value,lo,hi in zip(exact,w[::2],w[1::2],strict=True):
                        assert lo<=value<=hi,(x,y,lo,value,hi)
    print("Checked 360 interval pairs and their endpoints against rational arithmetic and 80-digit functions.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--surrogate",type=Path,default=REF/RAW)
    parser.add_argument("--bulk",type=Path,default=REF/"c1_bulk_cert.json")
    opt=parser.parse_args()
    scalars(opt.surrogate,opt.bulk)
    arithmetic()
