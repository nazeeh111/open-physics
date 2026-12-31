"""Regenerate the two illustrative TikZ curves from their parameterizations."""
from math import sqrt,log,pi,cos,sin
from pathlib import Path

def arc():
    T=.354
    low=-1-log(T)
    def left(u):
        return low+u+log(1-u)/2,sqrt(u*(1-u))
    a=0.;b=.5
    for _ in range(72):
        x=(a+b)/2
        p,h=left(x)
        if p*p+h*h<T*T:a=x
        else:b=x
    from math import atan2
    y=atan2(h,p)
    U=[left(a*(i/64)**2) for i in range(65)]
    V=[(T*cos(y*i/64),T*sin(y*i/64)) for i in range(65)]
    def curve(L):
        return ' --\n'.join(f'({x:.6f},{v:.6f})' for x,v in L)
    curves=[]
    for row in (U,V):
        arcrow=[(x,-h) for x,h in row[:0:-1]]+row
        curves.append(curve(arcrow if row is U else arcrow[::-1]))
    return ('\\def\\leftarc{'+curves[0]+'}\n\\def\\rightarc{'+curves[1]+'}\n')

def masses():
    T=.354
    lines=[]
    for j,(a,d,f) in enumerate([(.254,.4749378,1.9430622),(.278,.4457617,.9482383)]):
        atom=sqrt((T-a)*(d-T)*(f-T)/T)
        h=0.
        for left in (True,False):
            start=0. if left else d
            path=[(start,h)]
            N=32768
            for i in range(N):
                theta=pi/2*((i+.5)/N)
                u=sin(theta)**2
                if left:
                    x=a*u;h+=a*(1-u)*sqrt((d-x)*(f-x))/(T-x)/N
                else:
                    x=d+(f-d)*u;h+=(f-d)**2*u*(1-u)*sqrt((x-a)/x)/(x-T)/N
                if (i+1)%512==0:
                    v=sin(pi/2*(i+1)/N)**2
                    path.append((a*v if left else d+(f-d)*v,h))
            if left:
                path.append((T,h))
                lines.append(f'\\draw[atom] ({T:.6f},{h:.6f}) -- ({T:.6f},{h+atom:.6f});\n')
                h+=atom
            else:
                path.insert(0,(T,path[0][1]))
                path.append((2,h))
            style='lawA' if j==0 else 'lawB'
            lines.append('\\draw['+style+'] '+' --\n'.join(
                f'({x:.6f},{y:.6f})' for x,y in path)+';\n')
    return ''.join(lines)
if __name__=='__main__':
    root=Path(__file__).resolve().parent.parent
    (root/'arcs.tex').write_text(arc())
    (root/'cumulative.tex').write_text(masses())
