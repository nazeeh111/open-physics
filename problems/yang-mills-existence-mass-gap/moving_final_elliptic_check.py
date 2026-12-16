"""Exact temporal Green commutator checks for small noncommuting blocks."""
from fractions import Fraction as Q


def dot(a, b):
    return sum(u*v for u,v in zip(a,b))


def mv(A, x):
    return tuple(dot(row,x) for row in A)


def mm(A,B):
    return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def inv(A):
    (a,b),(c,d)=A
    det=a*d-b*c
    return ((d/det,-b/det),(-c/det,a/det))


def solve(J, rhs):
    C=((J[0][0]+2,J[0][1]),(J[1][0],J[1][1]+2))
    B = [inv(C)]
    y = [rhs[0]]
    for v in rhs[1:]:
        y.append(plus(v,mv(B[-1],y[-1])))
        B.append(inv(tuple(sub(u,w) for u,w in zip(C,B[-1]))))
    out = [(Q(0),Q(0))]*(len(rhs)+2)
    for j in reversed(range(len(rhs))):
        out[j+1]=mv(B[j],plus(y[j],out[j+2]))
    for i,v in enumerate(rhs):
        assert sub(sub(mv(C,out[i+1]),out[i]),out[i+2]) == v
    return out[1:-1]


def check():
    n = wrong = 0
    for k in range(4,11):
        for j in (-1,0,1):
            J = ((Q(j,4*k*k),Q(1,3*k)),(Q(1,3*k),Q(1,4)))
            for a,b in ((3,4),(5,-12),(8,15)):
                c = {3:5,5:13,8:17}[a]
                S = ((Q(a,c),Q(-b,c)),(Q(b,c),Q(a,c)))
                F = (Q(1,k),Q(j+2))
                SF = mv(S,F)
                X = solve(J,[F]+[(0,0)]*(k-2))
                XS = solve(J,[SF]+[(0,0)]*(k-2))
                Z = solve(J,[SF]*(k-1))
                lhs = sum(dot(SF,x)-dot(F,y) for x,y in zip(XS,X))
                SJ,JS = mm(S,J),mm(J,S)
                comm = tuple(sub(x,y) for x,y in zip(SJ,JS))
                rhs = sum(dot(z,mv(comm,x)) for z,x in zip(Z,X))
                assert lhs == rhs
                n += 1
                wrong += lhs != -rhs
    return n, wrong


if __name__ == "__main__":
    print("exact resolvent pairings, incorrect opposite signs:", *check())
