from transfer import *
f,x,pr=load(2,1)
C=chambers(f,x,pr,9)
transfers(f,C,pr,1.52,1,.001,550,'.scratch/t2.npz')
