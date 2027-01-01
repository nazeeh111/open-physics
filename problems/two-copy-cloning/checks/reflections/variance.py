"""Independent finite exclusion for the two compression gradients.

Use z=w/(1+w), r, a, b, where b is the second projection length.
All interval endpoints are integers in units of 10^(-10).
The side variables are indexed by + and -. Put
  P_i = n_i - (1-alpha_i B_i)/(1+alpha_i^2 B_i/d_i).
The two-point weighted variance identity removes both square roots from
the necessary trial inequality. After division by m_- it reads

 (A)   r^2 P_+/(1-z+z r^2) + P_- >= (r^2 a-b)^2/((2-z+z r^2)(1+r^2)s).

Here z=alpha_- and m_+= (1-z)/(1-z+zr^2). In particular the multiplier
of P_+ increases in both r and z. For the common gradient correction use
H = z r m_+ (1+r a)(r+b)/((1+r^2)s).

This proof uses only the standard library and writes no files.
"""

S = 10**10
S2 = S*S
S3 = S2*S


def up(p, q):
    return (p+q-1)//q


def side(mu, M, n, d, correction, beta_min):
    """m in [mu,M], n upper bound, d lower bound. Return an upper bound on P_i."""
    low = S-M
    high = S-mu
    pivot = min(high, max(low, S//2))
    # Maximize alpha*(1-alpha) exactly on its interval.
    inverse = (S - up(pivot*(S-pivot)*n, S2)
               + 2*low*d//S + (S+high)*d*d//(high*n))
    if not (inverse > 0 and 0 <= low <= high < S and 0 <= d <= S):
        raise ArithmeticError("invalid interval")
    if beta_min >= 0:
        J = S-S3*(low+d)**2//(S2-low*beta_min)**2
    else:
        J = up((S2-low**2)*(S2-d**2), S3)
    reject = 3*inverse*S2 > 4*J*(S+correction)**2
    early = 3*inverse > 4*J
    # B <= m*n-d. A lower bound on (1-alpha B)/(1+alpha^2 B/d)
    # results from replacing alpha and B by nonnegative upper bounds.
    # Since n <= (1+a_i^2)/s, B <= 4/s - 1 <= 1/3.
    beta = min(up(S, 3), max(0, up(M*n, S)-d))
    lower = S*(S2-high*beta)*d//(S2*d+high**2*beta) if d else 0
    return reject, early, n-lower


def certificate(box, branch):
    (z,Z),(r,R),(a,A),(b,B) = box
    # Use the lower corner for e <= 2/7, equivalently z(2+7r^2) <= 2(1+r^2).
    f, g = S2+r*r, S2+R*R
    if z*(2*S2+7*r*r) > 2*S*f or a*a > 3*S2 or b*b > 3*S2:
        return 1
    if 8*S2 + 2*A*B < 3*(a*a+b*b):
        return 1
    gap = max(0, a*b-S2, S2-A*B)**2//(12*S3)
    da, db = (gap, 0) if branch == 0 else (0, gap)
    if a*a + S*da > 3*S2 or b*b + S*db > 3*S2:
        return 1
    H, h = S2-S*Z+r*r, S2-S*z+R*R
    e = z*r*r//(S2-S*z+r*r)
    E = min(up(2*S, 7), up(Z*R*R, S2-S*Z+R*R))
    s, T = 3*S+e+e*e//(3*S), 3*S+E+up(E*E, 3*S)
    # alpha_+ = z r^2 / (1-z+zr^2).
    lo, hi = (S-z)*S2+z*r*r, (S-Z)*S2+Z*R*R
    m = (S-Z)*S3//hi
    M = up((S-z)*S3, lo)
    # (1+rA)^2/(1+r^2)=1+A^2-(r-A)^2/(1+r^2).
    # (r+B)^2/(1+r^2)=1+B^2-(1-rB)^2/(1+r^2).
    n = up(S2+A*A-S2*max(0,r-A,A-R)**2//g, s)
    N = up(S2+B*B-max(0,S2-R*B,r*B-S2)**2//g, s)
    # c_+ = r e, c_- = zr/(1-z+r^2).
    dist1 = max(0, a-up(R*E,S), r*e//S-A)
    dist2 = max(0, b-up(Z*R*S,H), z*r*S//h-B)
    # (1+u)m_+ = 1-alpha_+ r^2/(1+r^2), (1+u)m_- = 1-z/(1+r^2).
    u = S - up((S-m)*R*R,g)
    v = S - up(S2*Z,f)
    d = (e*e//3 + S*da + u*dist1**2//S)//T
    D = (e*e//3 + S*db + v*dist2**2//S)//T
    if d > S or D > S:
        return 1
    # z*r*m_+ <= r/(1+r)^2 <= 1/4 since (1-z-zr)^2 >= 0.
    cap = min(up(Z*R*M,S2),S//4)
    correction = up(cap*(S2+R*A)*(R+B),f*s)
    deficit = up(max(S2-a*b,A*B-S2)**2,12*S3)
    # Lower bounds on the signed B_i = n_i + (3-a_i^2-Delta_i)/s - 1.
    midA = ((S2+r*a)**2//g+max(0,3*S2-A*A-S*deficit*(branch==0)))//T-S
    midB = (S2*(r+b)**2//g+max(0,3*S2-B*B-S*deficit*(branch==1)))//T-S
    fail, small, p = side(m, M, n, d, correction, midA)
    if fail:
        return 2
    fail2, small2, q = side(S-Z, S-z, N, D, correction, midB)
    if fail2 or (small and small2):
        return 2
    # Trial (A) after dividing by m_- and completing a weighted square.
    num, den = (S*R*R,hi) if p >= 0 else (S*r*r,lo)
    dist = max(0,b*S2-R*R*A,r*r*a-B*S2)
    if (p*num+q*den)*((2*S-z)*S2+z*R*R)*g*T < den*S*dist**2:
        return 3
    return 0


def run(branch, axes=(3,1,2,0)):
    root = ((0,4*S//5),(0,S),(0,7*S//4),(0,7*S//4))
    todo = [(root,0)]
    counters = [0]*4
    depth = 0
    while todo:
        cell, level = todo.pop()
        depth = max(depth, level)
        why = certificate(cell, branch)
        counters[why] += 1
        if not why:
            axis = axes[level % len(axes)]
            x,y = cell[axis]
            mid = (x+y)//2
            if mid == x or level > 72:
                raise ArithmeticError((branch, counters, level, cell))
            for piece in [(x,mid), (mid,y)]:
                todo.append((cell[:axis]+(piece,)+cell[axis+1:],level+1))
    if sum(counters[1:]) != counters[0]+1:
        raise ArithmeticError("leaf count")
    print("loss", branch, "splits, domain, derivative, variance", counters, "depth", depth)


if __name__ == "__main__":
    run(0)
    run(1)
