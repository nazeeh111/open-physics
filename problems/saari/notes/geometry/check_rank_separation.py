"""Replay the mass separation in star-rank-one.md.

Uses SymPy, the standard Python library and a C++17 compiler. No cached
results, algebraic approximations or third-party certificate files.
"""
from fractions import Fraction as Q
from math import comb, factorial, gcd, isqrt
from functools import reduce
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
import os
import sympy as s
import rank_equations as eq
import rank_quotient as qr

if not __debug__:
    raise RuntimeError("Assertions are required")
prime=536881153
assert all(prime%i for i in range(2,isqrt(prime)+1))

# (multiplicity in the resultant, u polynomial, common v multiplicity,
#  coefficients of v(u), forbidden polynomial vanishing at this point).
bases=[
 (4,[-37,314,-939,1134,-456,81],1,
  [Q(k,7061) for k in (2040,-12963,26432,-11606,2052)],eq.Disc),
 (8,[-3,24,-62,9,174,-138,-135,135],2,
  [Q(k,11) for k in (5,-32,56,82,-183,-45,135)],eq.E),
 (40,[-1,3],4,[Q(1,27)],eq.Disc),
 (108,[-1,1],4,[],eq.v),
 (120,[1,-3,3],4,[0,Q(1,3)],eq.Disc),
 (168,[-3,4],6,[Q(1,4)],eq.H),
 (320,[-1,4],8,[],eq.v),
]

def exact_eval(f,c):
    # Evaluation at v=c(u) in Q[u]/(f).
    n=len(f)-1
    def mul(u,v):
        a=[0]*(len(u)+len(v)-1)
        for i,x in enumerate(u):
            for j,y in enumerate(v):a[i+j]+=x*y
        while len(a)>n:
            z=Q(a.pop(),f[-1])
            i=len(a)-n
            if z:
                for j,x in enumerate(f[:-1]):a[i+j]-=z*x
        return a+[0]*(n-len(a))
    def val(p):
        a=[0]*n
        for row in p[::-1]:
            a=[x+y for x,y in zip(mul(a,c),mul([1],row))]
        return a
    return val


def divide(f,h):
    """Exact division in Z[u], lists in ascending order."""
    z=f[:]
    q=[0]*(len(f)-len(h)+1)
    for j in range(len(q)-1,-1,-1):
        v,r=divmod(z[-1],h[-1])
        assert not r
        q[j]=v
        for i,c in enumerate(h):z[i+j]-=v*c
        assert z.pop()==0
    assert not any(z)
    return q


def reduced(co):
    a=qr.trim([int(x)%prime for x in co])
    assert len(a)==len(co) and len(a)>1
    assert qr.gcdp(a,qr.diff(a,prime),prime)==[1]
    qr.R.setup(a,prime)


def check_bases(f,g,l):
    for m,h,k,c,bad in bases:
        for _ in range(m):f=divide(f,h)
        ev=exact_eval(h,c)
        assert not any(ev(eq.rows(bad)))
        for a in (g,l):
            for j in range(k):
                val=ev([[x*comb(i,j)for x in row]for i,row in enumerate(a)if i>=j])
                assert not any(val)
        reduced(h)
        assert len(qr.solve(g,l))==k+1
        print('removed multiplicity',m,'common v degree',k,flush=True)
    return f


def separate(g,l,co):
    reduced(co)
    a=qr.solve(g,l,regular=True)
    assert len(a)==2
    v=-a[0]
    assert not qr.val(g,v) and not qr.val(l,v)
    def at(poly):return qr.val(eq.rows(poly),v)
    inv=at(eq.N).inv()
    e2=v**3*at(eq.M2)*inv**2
    e3=v**6*at(eq.h)*inv**3
    disc=e2**2-4*e2**3-4*e3-27*e3**2+18*e2*e3
    disc.inv()
    char=qr.char_poly(e3)
    assert qr.gcdp(char,qr.diff(char,prime),prime)==[1]
    print('distinct masses and distinct products at',len(co)-1,'projected roots',flush=True)


def check_small():
    # Exact Sylvester resultants and characteristic-zero gcds in small fibers.
    x,y=s.symbols('u v')
    def poly(a):return sum(int(c)*x**i*y**j for (i,j),c in a.items())
    a=poly(eq.E)
    # At these projected roots all common v values are invalid.
    fibers={
        (-1,1):([[]],eq.v),
        (0,1):([[],[Q(-1,8)]],eq.v*eq.H),
        (-3,4):([[Q(1,4)]],eq.H),
        (-1,4):([[]],eq.v),
        (1,-3,3):([[0,Q(1,3)]],eq.Disc),
        (-18,91,-139,67):([[Q(3,2),Q(-35,6),Q(31,6)]],eq.N),
    }
    for degree,p in eq.equations():
        b=poly(p)
        f=s.Poly(a,y,x).resultant(s.Poly(b,y,x))
        assert not f.is_zero
        part=s.Poly(1,x,domain=s.ZZ)
        for fac,m in f.factor_list()[1]:
            if fac.degree()==degree:
                assert m==1
                part*=fac
                continue
            assert fac.degree()<=3
            key=tuple(int(c) for c in reversed(fac.all_coeffs()))
            values,forbidden=fibers[key]
            g,l=eq.rows(eq.E),eq.rows(p)
            reduced(key)
            qr.R(g[-1]).inv()
            if key==(0,1):
                assert s.Poly(a.subs(x,0),y).monic().as_expr()==y**2+y/8
                assert s.expand(poly(eq.v*eq.H).subs(x,0)+8*y*y+y)==0
                continue
            if key==(-1,1):
                # E(1,v) is a nonzero constant times v squared.
                assert s.Poly(a.subs(x,1),y).monic().as_expr()==y**2
                continue
            # The degree of the gcd in characteristic zero cannot exceed
            # that after reduction: E retains its degree at every root.
            assert len(qr.solve(g,l))==len(values)+1,(degree,key)
            for vv in values:
                ev=exact_eval(key,vv)
                assert not any(ev(eq.rows(forbidden)))
                assert not any(ev(g)) and not any(ev(l)),(degree,key)
        assert part.degree()==degree
        co=[int(x)for x in reversed(part.all_coeffs())]
        # E always has degree two on this remaining fiber.
        reduced(co)
        qr.R(eq.rows(eq.E)[-1]).inv()
        separate(eq.rows(eq.E),eq.rows(p),co)


def recover(g,l):
    here=Path(__file__).resolve().parent
    with TemporaryDirectory(prefix='saari-rank-') as tmp:
        exe=Path(tmp)/'resultant'
        run([os.environ.get('CXX','c++'),'-std=c++17','-O3',
             str(here/'rank_resultant.cpp'),'-o',str(exe)],check=True)
        tables=[]
        for rows in (g,l):
            tables.append(str(len(rows))+' '+str(len(rows[0])))
            tables.extend(' '.join(map(str,r))for r in rows)
        data=run([str(exe)],input='\n'.join(tables)+'\n',text=True,stdout=PIPE,check=True).stdout
    # Ascending coefficient vectors on each prime, computed by evaluation at
    # 2048 roots of unity. The weighted degree bound in the note gives 1702.
    A=[0]*1703
    M=1
    for line in data.splitlines():
        p,*b=map(int,line.split())
        assert 2**29<p<2**30 and len(b)==len(A)
        assert all(0<=x<p for x in b)
        inv=pow(M,-1,p)
        A=[x+((y-x)*inv%p)*M for x,y in zip(A,b)]
        M*=p
    assert M>2*factorial(65)*2**(61*49+145*16)
    A=qr.trim([x if 2*x<M else x-M for x in A])
    assert len(A)==1501
    c=reduce(gcd,A)
    print("exact resultant degree",len(A)-1,"coefficient modulus bits",M.bit_length(),flush=True)
    return [x//c for x in A]


def check_large():
    g,l=eq.large()
    f=check_bases(recover(g,l),g,l)
    assert len(f)==549
    separate(g,l,f)


if __name__=='__main__':
    check_small()
    check_large()
    print("PASS all five separation tests")
