if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
d=json.loads(Path('references/goal_b_coercivity_cert.json').read_text())
knots=list(map(Q,d['knots']))
assert knots[0]==0 and knots[-1]==1 and len(knots)==21
assert [k for k in range(21) if knots[k]+knots[-1-k]!=1]==[]
print('knots',knots[:2],knots[-2:])
j=gd=Q('0.0000021')
eg=Q('0.000011');em=Q('0.0013')
alpha=Q('.388');C=Q(181)
G=Q(11)
coef=(1+j)*Q('.095')+Q(10,3)*j
def margin(l,K,f,d):
    assert f<1
    return (l/(1+l*K/(1-f))-d-em)/(1+j)
K=Q('.0003')
f=4*K*G
b=Q(1,8)/(1+Q(1,8)*K/(1-f))-4*coef**2
mu=((1-eg/alpha)*b-em-eg*C/alpha)/(1+j)
print('double',float(mu));assert mu>Q('.08')
K=Q('.001')
f=2*K*G
m=margin(Q('.57'),K,f,2*coef**2)
print('acoustic',float(m));assert m>Q('.549')
assert (Q('.565')-eg)/(1+gd)>Q('.564')
K=Q('.0004');tau=Q('.12');P=Q('.65')
for raw in ['.21 .054 .04','.60 .103 .07','1.05 .142 .10','1.30 .160 .12']:
    l,r,b=map(Q,raw.split())
    h=Q(11,7)*r
    f=P*(1+1/tau)*11*K
    d=P*(1+tau)*(coef+Q('3.54')*h)**2
    m=margin(l,K,f,d)-(1/Q('.119')-1)*h*h
    print('neighborhood',float(m));assert m>b
    assert (Q('.12')-eg)/(1+gd)>Q('.119')
K=Q('.001')
for raw in ['1.196 .519 0 .52 1.2 .5 0','2.24 0 .57 .00002 2.295 .5 .043','.46 0 .40 .00002 .491 .35 .029','3.40 0 0 .00002 3.45 .5 0','2.70 0 .85 .00002 2.80 .75 .075','1.65 0 1.12 .00002 1.788 1 .120']:
    m,h,p,w,l,P,d=map(Q,raw.split())
    f=Q('.4') if p else Q()
    assert not p or 1/p+coef**2/d+11*K/f<1/P
    assert (w-eg)/(1+gd)>h
    mm=margin(l,K,f,d)
    print('axis',float(mm));assert mm>m
a=Q('.655');g=Q('.018')*7+Q('.482')*a
assert Q('1.196')-Q('.21')*Q('.518')/g>Q('.945')
assert 1/Q('.58')+((1+j)*Q('.093')+Q(10,3)*j)**2/Q('.035')+G*K/Q('.5')<2
assert Q('.035')+em+2*Q('.48')**2*K+2*j<Q('.037')
print('grid losses OK')
for rsite,rproj,rnormal in [(Q('1.119'),Q('.49'),Q('.404')-Q('.11')*Q('.49')),(Q('1.225'),Q('.504'),Q('.456')-Q('.175')*Q('.504'))]:
    assert (rsite-rnormal)**2+rproj**2<Q('1.01999')**2
print('site radii OK')
