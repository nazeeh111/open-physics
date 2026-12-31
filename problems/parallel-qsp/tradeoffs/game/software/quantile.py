"""Midpoint-quantile proposals for the two explicit root distributions."""
from math import sin, pi, sqrt
from bisect import bisect_left
from collections import Counter
import json
import sys

S=10**10
T=.354

def propose(k,a,d,f,number,panel=1<<16):
    # Density on two intervals, then insert the atom.
    m=sqrt((T-a)*(d-T)*(f-T)/T)
    sites=[];total=0.
    for left in (True,False):
        for j in range(panel):
            theta=pi/2*((j+.5)/panel)
            u=sin(theta)**2
            if left:
                x=a*u
                mass=a*(1-u)*sqrt((d-x)*(f-x))/(T-x)/panel
            else:
                x=d+(f-d)*u
                mass=(f-d)**2*u*(1-u)*sqrt((x-a)/x)/(x-T)/panel
            total+=mass
            sites.append((total,x))
        if left:
            total+=m
            sites.append((total,T))
    counts=Counter()
    for j in range(number):
        level=total*(j+.5)/number
        i=bisect_left(sites,(level,-1.))
        counts[round(S*sites[i][1])]+=1
    return sorted(counts.items())

def sample(k):
    # Closest feasible population to 0.482 k.
    b=(482*k+500)//1000
    p=b+k//2
    left=propose(k,.254,.4749378,1.9430622,p)
    right=propose(k,.278,.4457617,.9482383,b)
    return {'k':k,'A':left,'B':right}

if __name__=='__main__':
    print(json.dumps([sample(int(k)) for k in sys.argv[1:]],separators=(',',':')))
