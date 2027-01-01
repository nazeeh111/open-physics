"""Independent interpolation of the cleared curvature test."""
from math import factorial


def value(D, w, v):
    """Evaluate H^14 A^13 K at B=w/H, g=N/A by homogeneous arithmetic."""
    H = 3*(1+w)
    A = H*w*(1+v)
    N = (w*H*(1+D)+7*w*w+3*D*D*H*H)*v
    # B, h, T, R have denominator A and g=N/A.
    B = w*w*(1+v)
    T = (1+D)*A+N
    h = T+B
    R = h*D+B
    # Z, C, V, G, E have denominator A^2.
    Z = D*A*A+h*B
    C = D*D*A*A-B*B+Z
    G = T*T-(D+1)**2*A*A
    V = G+C
    E = D*V+C
    # L,Y,U have denominators A^4, A^6, A^7 respectively.
    L = h*h*C-G*Z
    Y = B*(2*D*R*G*A*A-T*L)
    U = h*C*L
    # K=h R T U^2 M(Z Y/U), with M as in the curvature argument.
    # K is cleared to denominator A^20 here.
    K = h*R*T*Z*Y*(R*V*Y+2*E*U)
    K += U*U*(h*R*(D+1)*((D+1)*A*A+B*T)*C+h*R*T*D*B*G-G**2*B**2*D)
    out,rem = divmod(K*H**14,A**7)
    if rem:
        raise ArithmeticError("nonintegral evaluation")
    return out


def polynomial(samples, origin):
    """Recover ordinary powers from equally spaced samples by exact differences."""
    remainder = list(samples)
    coeff = []
    while remainder:
        x, r = divmod(remainder[0], factorial(len(coeff)))
        if r:
            raise ArithmeticError("nonintegral coefficient")
        coeff.append(x)
        remainder = [b-a for a,b in zip(remainder,remainder[1:])]
    out = [coeff[-1]]
    for j in reversed(range(len(coeff)-1)):
        old = out+[0]
        out = [s-(origin+j)*t for s,t in zip([coeff[j]]+out,old)]
    return out


def run():
    # K has degrees at most 21,14,13 in D,B,g (T=1+D+g, C=D^2+D+BT).
    # Hence H^14 A^13 K has degrees at most 47,40,13 in D,w,v.
    # Start w at 1 to avoid zero denominator.
    table = [[[value(D,w,v) for D in range(48)]
              for w in range(1,42)] for v in range(14)]
    for origin in (0,0,1):
        table = [[polynomial(row,origin) for row in col] for col in table]
        table = [[list(t) for t in zip(*rows)] for rows in zip(*table)]
    # Cyclic axes: v,w,D -> w,D,v -> D,v,w -> v,w,D.
    counts = []
    for plane in table:
        values = [x for line in plane for x in line]
        if min(values) < 0 or not max(values):
            raise ArithmeticError("coefficient failure")
        counts.append(sum(1 for x in values if x))
    # Re-evaluate away from every interpolation node.
    for D, w, v in [(53,43,17),(97,109,73)]:
        obtained = sum(c * D**k * w**j * v**i
                       for i, plane in enumerate(table)
                       for j, line in enumerate(plane)
                       for k,c in enumerate(line))
        if obtained != value(D,w,v):
            raise ArithmeticError("reconstruction failure")
    print("Positive coefficients", counts)


if __name__ == "__main__":
    run()
