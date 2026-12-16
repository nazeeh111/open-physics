"""Independent finite-spin checks for crossing-pressure, Sections 9–10."""
from decimal import Decimal as D, getcontext
from math import comb

getcontext().prec = 75
precision = D('1e-50')


def check(V, c0, n):
    # V independent two-state spins, grid u=1/V, time T=1.
    # Each spin has heat eigenvalues 1 and lam at one step.
    lam = 1 - D(c0)/V
    h = V//4
    W = lambda length: (1+lam**length)**V
    binoms = [D(comb(V, k)) for k in range(V+1)]
    rows = D(2)**V

    def kernel(length):
        diag, cross = (1+lam**length)/2, (1-lam**length)/2
        return [diag**(V-d)*cross**d for d in range(V+1)]

    def probs(length):
        return [b*rows*x*y/W(length) for b,x,y in
                zip(binoms, kernel(h), kernel(length-h))]

    p = probs(V)
    L = W(V).ln()
    assert abs(sum(p)-1) < precision
    mi = sum(r*(r*rows/b).ln() for r,b in zip(p,binoms))
    assert mi >= 2*L-W(2*(V-h)).ln()

    eps = D(n)/V
    r = D('1.5')*eps*(1/eps).ln()
    kh = kernel(h)
    mask = [(x*rows).ln() > L+r*V for x in kh]
    assert any(mask) and not all(mask)
    mass = sum(x for x,ok in zip(p,mask) if ok)
    conditional = sum(x/mass*(x*rows/(b*mass)).ln()
                      for x,b,ok in zip(p,binoms,mask) if ok)
    assert conditional >= L+r*V

    # Direct expansion of the filter at each Hamming distance, with signs.
    filt = [D(0)]*(V+1)
    altmass = D(0)
    for i in range(n+1):
        coeff = (-1)**i * comb(n,i)
        filt = [x+coeff*y for x,y in zip(filt,kernel(V-h+i))]
        mass_i = sum(y for y,ok in zip(probs(V+i),mask) if ok)
        altmass += coeff*W(V+i)*mass_i
        assert mass_i**2 <= mass*W(V)/W(V+i)

    ftrace = sum(b*rows*f*k for b,f,k in zip(binoms,filt,kh))
    spectral = sum(b*lam**(V*j)*(1-lam**j)**n
                   for j,b in enumerate(binoms))
    assert abs(ftrace-spectral) < precision*W(V)
    fmasked = sum(b*rows*f*k for b,f,k,ok
                  in zip(binoms,filt,kh,mask) if ok)
    assert abs(fmasked-altmass) < precision*W(V)
    hsf = sum(b*rows*f**2 for b,f in zip(binoms,filt))
    hsb = sum(b*rows*k**2 for b,k,ok in zip(binoms,kh,mask) if not ok)
    assert hsf <= W(V)*(8*eps/D(1).exp())**(2*n)
    assert hsb <= W(V)*(r*V).exp()
    return any(f < 0 for f in filt), fmasked > ftrace/2


if __name__ == '__main__':
    count = unsigned_failures = detected = 0
    for V in (64, 96, 128):
        for c0 in (1, 2, 3):
            for n in (1, 2):
                mixed, good = check(V,c0,n)
                count += 1
                unsigned_failures += mixed
                detected += good
    print(f'{count} Hamming checks, {unsigned_failures} kernels with negative entries, '
          f'{detected} masses above half the spectral trace')
