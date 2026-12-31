"""Replay the full-rank star test of the distance surface with equal masses."""
import check_surface_star as test
mass=(1,1,1,1)
for t in range(2,60):
    G,T,V,Ls=test.initial(mass,t)
    prepared=test.diagonalize(Ls)
    if prepared:break
assert prepared
change,test.RED,roots=prepared
print('Equal masses',t,G,roots,test.RED,flush=True)
K=V(*test.vector(change,test.vecvars()))
Tmul=test.mul
assert not test.tr(Tmul(T,Tmul(test.trans(K),Tmul(G,K))))
Y=Tmul(G,K)
assert not test.tr(Tmul(Tmul(T,G),Tmul(T,Tmul(test.trans(K),Y))))-test.tr(Tmul(Tmul(T,Y),Tmul(T,Y)))
fs=test.spray(mass,G,K)
err=[test.check(fs[0][i],fs[1][i],"inactive "+str(i)) for i in range(3)]
err.append(test.check(*test.cube_top(fs,mass[1:]),"all vanish"))
err.append(test.check(*test.unit_top(fs,mass[1:]),"all units"))
print('Equal-mass deficiencies',err,flush=True)

assert t==9 and err==[0,0,0,0,0]
