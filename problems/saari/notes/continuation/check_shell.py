"""Independent rational check of the minimax scalar comparison margin."""
from fractions import Fraction as F

def margin(x, h):
    c = (h**3-1)/(h*h+1)
    t = 1/(2*h*h)
    b = F(3,2)+2*x*x-2*x
    assert h*h/2-c*c*t > 0
    return 1-h*h+h*h*b/2-c*c*((1-t)*(2-x)**2+t*(b-x*x))

def check(h):
    c = margin(F(0),h)
    b = (margin(F(1),h)-margin(F(-1),h))/2
    a = margin(F(1),h)-b-c
    assert a>0 and 0 < -b/(2*a) < F(1,2)
    mu = c-b*b/(4*a)
    assert mu==margin(-b/(2*a),h)
    return mu,-b/(2*a)

if __name__=='__main__':
    for h in (F(1237,1000), F(1238,1000)):
        mu,x=check(h)
        assert (mu>0)==(h==F(1237,1000))
        print('h',h,'quadratic minimum',mu,'≈',float(mu),'at x≈',float(x))
