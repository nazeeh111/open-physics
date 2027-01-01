"""Break the straight-chain arrangement by coupled rotations and site replacement.
The cubic cover supplies exact translations. Distinct site positions move freely.
"""
import argparse, json
from collections import Counter
from pathlib import Path
from itertools import product
import numpy as np
from scipy.optimize import minimize
from cubic import Sites

def perturb(theta,edit,rng):
    # Each pair is originally centered on a point with two odd coordinates.
    blocks=[]
    for angles in theta:
        local=[np.zeros(3),np.ones(3)]
        for k,t in enumerate(angles):
            axis=np.zeros(3)
            axis[(k+1)%3]=np.cos(t)
            axis[(k+2)%3]=np.sin(t)
            h=np.ones(3)
            h[k]=0.
            local.extend((h+axis*.5,h-axis*.5))
        blocks.append(np.array(local))
    if edit is not None:
        op,k=edit
        if op=='remove':
            blocks[-1]=np.delete(blocks[-1],k,axis=0)
        elif op=='split':
            v=rng.standard_normal(3)
            v*=.37/np.linalg.norm(v)
            z=blocks[-1][k].copy()
            blocks[-1][k]=z-v
            blocks[-1]=np.vstack((blocks[-1],z+v))
        elif op=='reorient':
            v=rng.standard_normal(3)
            v*=.5/np.linalg.norm(v)
            z=np.mean(blocks[-1][k:k+2],axis=0)
            blocks[-1][k:k+2]=[z-v,z+v]
    return [X+rng.normal(scale=.015,size=X.shape) for X in blocks]

def cover(blocks,m):
    if m==0:
        P=np.eye(3)*2.
        shifts=[np.zeros((1,3))]
        a=2.
    else:
        chi=np.array([int(k<m) for k in range(3)])
        u=np.array(list(product([0,1],repeat=3)))
        T=u[(u@chi)%2==0]
        shifts=[T*2.,(T+np.array([1,0,0]))*2.]
        a=4.
        # Basis of all period translations p with p.chi even.
        P=np.eye(3)*2.
        P[0,0]=4.
        P[1:m,0]=-2.
    orbits=[((x+shift)/a,np.broadcast_to(np.eye(3),(len(shift),3,3))/a)
                    for X,shift in zip(blocks,shifts) for x in X]
    S=Sites(orbits)
    return S,P*(S.a/a)

def to_record(S,L,u):
    X=S.pos(u)[S.rep]
    R=X@np.linalg.inv(L)
    X=(R-np.floor(R+1e-9))@L
    return X.tolist(),L.tolist()

def repel(S,u):
    ii=np.repeat(S.rep,S.n)
    jj=np.tile(np.arange(S.n),len(S.rep))
    active=(ii!=jj)
    ii,jj=ii[active],jj[active]
    I,J=S.labels[ii],S.labels[jj]
    def pair(y):
        X=S.pos(y)
        D=X[ii]-X[jj]
        D-=S.a*np.rint(D/S.a)
        w=np.minimum(np.einsum('ij,ij->i',D,D)-1.04**2,0.)
        g=4*w[:,None]*D
        grad=np.zeros_like(y).reshape(-1,3)
        np.add.at(grad,I,g)
        np.add.at(grad,J,-g)
        return w@w,grad.ravel()
    opt=minimize(pair,u,method='L-BFGS-B',jac=True,
                 options={'maxiter':16,'ftol':1e-11,'gtol':1e-6})
    return opt.x

def run(args):
    rng=np.random.default_rng(args.seed)
    seen=Counter()
    issues=Counter()
    with Path(args.out).open('x') as f:
        for m in range(4):
            n=2 if m else 1
            for i in range(args.samples):
                choice=i%8
                angles=rng.uniform(-1,1,size=(n,3))
                edit=None
                if choice<=1:
                    angles=np.full((n,3),np.pi/4)*np.sign(angles)
                elif choice<=3:
                    angles*=np.pi/2
                else:
                    angles*=.26
                    k=int(rng.choice([0,1,2,4,6]))
                    if choice==4:
                        edit=('reorient',max(2,k))
                    elif choice==5:
                        edit=('remove',k)
                    elif choice==6:
                        edit=('split',k)
                    else:
                        angles[-1]+=np.pi/2
                S,L=cover(perturb(angles,edit,rng),m)
                u=repel(S,np.zeros(S.d))
                start=S.objective(u)[0]
                if start>5.7:
                    issues['poor start']+=1
                    continue
                opt=minimize(S.objective,u,jac=True,method='L-BFGS-B',
                             options={'maxiter':65,'maxls':18,'ftol':3e-14,'gtol':3e-8})
                A=opt.fun
                label=f'rot{m}-{i}'
                key=(m,len(S.rep),round(A,8))
                seen[key]+=1
                if seen[key]>1 or A>5.38:continue
                points,periods=to_record(S,L,opt.x)
                item=dict(name=label,edit=edit,N=len(S.rep),angles=angles.tolist(),initial=start,
                          flat=float(A),gradient=float(np.linalg.norm(opt.jac)),nearest=S.closest(opt.x),
                          points=points,periods=periods)
                f.write(json.dumps(item,separators=(',',':'),allow_nan=False)+'\n')
                f.flush()
                print(label,len(S.rep),f'{A:.10f}',f'{item["gradient"]:.3g}',flush=True)
            print('modulation',m,'total',sum(seen.values()),'issues',dict(issues),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out')
    p.add_argument('--samples',type=int,default=24)
    p.add_argument('--seed',type=int,default=73819)
    run(p.parse_args())
