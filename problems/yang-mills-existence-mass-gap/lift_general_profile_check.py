"""Finite checks on projected flags and homogeneous endpoint exponents."""
from fractions import Fraction as Q
from itertools import combinations, product


def mesh():
    total=0
    for d in range(2,14):
        for k in range(2,d+1):
            for length in range(1,d+2-k):
                for flags in combinations(range(k+1,d+2),length):
                    for vertical in range(length+1):
                        horizontal=[a-int(j>=vertical) for j,a in enumerate(flags)]
                        if max(horizontal)>d:
                            continue
                        assert all(h>=k+j for j,h in enumerate(horizontal))
                        assert k+length-1<=d
                        total+=1
    return total


def harmonic():
    rows=0
    for N in range(1,25):
        H=sum(Q(1,i+1) for i in range(N+1))
        p=[Q(1)]*(N+1)
        for m in range(1,14):
            partial=Q(0)
            q=[]
            for n in range(N+1):
                partial+=p[n]/(1+n)
                q.append(partial)
            assert q[-1]<=H**m
            p=q
            rows+=1
    return rows


def remainder():
    checks=0
    for n in range(2,9):
        for k in range(2,n+1):
            for xs in product(range(3),repeat=n):
                total=sum(xs)
                r=sum(sorted(xs)[:n-k+1])
                # Sum of ordered products of k distinct entries.
                e=[1]+[0]*k
                for x in xs:
                    for i in range(k,0,-1):
                        e[i]+=i*x*e[i-1]
                assert r**k<=e[k]<=total**k
                checks+=1
    return checks


if __name__=="__main__":
    print("free-axis dimension patterns:",mesh())
    print("harmonic upper estimates:",harmonic())
    print("ordered deletion inequalities:",remainder())
