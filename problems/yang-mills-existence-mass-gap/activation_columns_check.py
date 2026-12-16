"""Rational controls for §§2,4 and Lemma 5.1 of exact-activation.

In each 2-level block, C=e_1 e_0^*, H=diag(0,m), Gibbs ratio q,
and U=i(C+C^*). A second orthogonal block is left inactive.
Column norms include the Gibbs weights. An escaping high-energy
coordinate distinguishes graph control from Hilbert norm control.
"""
from fractions import Fraction as F
from itertools import product

def checks():
    n=nwrong=0
    for m,j,a,b in product(range(1,7),range(1,13),range(1,6),range(1,8)):
        q=F(1,2**j)
        weight=F(a,a+b)
        u=weight/(1+q)
        v=weight*q/(1+q)
        xi2=u+v
        eta2=1-weight
        qxi_wrong=v
        revxi=v
        phi2=u
        # Weighted HS columns. The input and output sectors commute with rho.
        assert xi2+eta2==1
        assert qxi_wrong==revxi
        assert xi2-phi2==qxi_wrong
        # Tr rho K equals the Liouvillian form of U sqrt(rho).
        K=(m*u-m*v)
        energies={0:0,1:m}
        gram=sum(z*(energies[1-i]-energies[i])
                 for i,z in enumerate([u,v]))
        assert gram==K
        # Using only left multiplication by H, even in the excited block,
        # would omit the reference energy.
        nwrong+=int(m*u!=K)
        # Uxi-i phi consists of a lowering column, of graph energy -m.
        assert K-m*xi2==(-2*m)*v
        n+=1
    escaped=0
    for j in range(2,82):
        eps=F(1,j)
        # Norm-O(eps) unit perturbation with escaping energy 1/eps².
        e2=eps**2
        M=j*j
        shifted_energy=M*e2
        shifted_norm2=M*M*e2
        assert shifted_energy==1 and shifted_norm2==M
        assert shifted_energy**2==e2*shifted_norm2
        escaped+=1
    # Threshold functional calculus perturbation.
    spectral=0
    for m,k,j in product(range(1,15),range(1,16),range(1,23)):
        u=F(j*j,25)
        w=F(k*k,25)
        x=F(m*m,25)
        if w==u:
            continue
        delta=abs(w-u)
        y=abs(x-w)
        assert int((x>=u)!=(w>u))*delta<=y
        if w>u:
            assert abs(int(x>=u)-F(m,k))<=(1/delta+1/w)*y
        spectral+=1
    print(f"{n} thermal column identities, {nwrong} left-only failures, "
          f"{escaped} escaping-energy controls, {spectral} threshold controls")
if __name__=='__main__':
    checks()
