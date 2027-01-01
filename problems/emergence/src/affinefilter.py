"""Projected angular variance for the affine model. Keep the original forecast in affinelaw."""
import math
from scipy.integrate import solve_ivp,quad
from affinelaw import coeff,transient

def projected(H,Q,R):
    f=coeff(H,Q,R)
    U=f['a']**2
    return f['noise']*(R+U+H)/(R+2.*U+H)
def corrected(H,Q,rho):
    f=transient(H,Q,rho)
    if f['g']<=0.:return dict(f,filtered=True)
    U=f['a']**2
    def drift(t,y):
        R,L,B,C=y
        f0=coeff(H,Q,R)
        return [-f0['S']*R*(1.-H/(R+U)),f0['g']-f['g'],
                math.exp(-2.*(L+f['g']*t))*projected(H,Q,R),
                math.exp(-2.*(L+f['g']*t))*f0['noise']]
    t0=300.
    s=solve_ivp(drift,(0.,t0),[rho*rho,0.,0.,0.],method='DOP853',rtol=2.e-12,atol=5.e-15)
    if not s.success:raise ValueError(s.message)
    R,L,B,C=s.y[:,-1]
    tail=math.exp(-2.*(L+t0*f['g']))/(2.*f['g'])
    assert abs(math.exp(L)-f['C'])<2.e-9
    assert abs(C+tail*f['noise']-f['added'])<2.e-8
    return dict(f,noise=projected(H,Q,0.),added=float(B+tail*projected(H,Q,0.)),filtered=True)
if __name__=='__main__':
    for H,Q in ((.125,-.8),(.25,-.8),(.25,-.5),(.275,-.74),(.275,-.65),(.275,-.63)):
        print(H,Q,'projected',corrected(H,Q,.5),'uncorrected',transient(H,Q,.5)['added'])
