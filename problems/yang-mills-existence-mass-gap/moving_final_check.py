"""Exact signed angular factors, periodic sweep supports and unused-bond tests."""
from fractions import Fraction as Q
from itertools import product


def run():
    counts = dict(shifts=0, sweeps=0, partial=0, winding=0)
    for a in range(1,18):
        for b in range(1,8):
            # Symmetric row on the four-cycle, first nonconstant Fourier mode.
            row = [Q(4*a+b), Q(a+b), Q(b), Q(a+b)]
            row = [t/sum(row) for t in row]
            alpha = min(row[i]/row[i-1] for i in range(4))/2
            difference = [row[i]-alpha*row[i-1] for i in range(4)]
            assert min(difference)>=0 and sum(difference)==1-alpha
            rho = row[0]-row[2]
            assert (1+alpha*alpha)*rho*rho <= (1-alpha)**2
            assert (difference[0]-difference[2])**2+(difference[1]-difference[3])**2 == (1+alpha*alpha)*rho*rho
            counts["shifts"]+=1
    for n in range(5,19):
        # Each interval has 12 links and candidate windows of three links.
        T=12*n
        for b,a,c in product(range(2,8),repeat=3):
            end0 = b + 3
            before = [0]*T
            for i in range(1,n):
                start=12*i+(a if i%2 else c)
                # Labels 1, 2 and 3 mark translation, backward and forward windows.
                after = [0]*T
                for t in range(end0,start):
                    after[t]=1
                for t in range(b,end0):
                    after[t]=2
                for t in range(start,start+3):
                    after[t]=3
                delta = [j for j in range(T) if before[j]!=after[j]]
                assert all(12*(i-1)<=j<12*(i+1) for j in delta)
                counts["partial"]+=1
                before=after
            assert all(j<12 or j>=T-12 for j in range(T) if before[j]!=1)
            counts["sweeps"]+=1
    # Adjacent strips with no unused time link carry a nonzero temporal
    # winding Fourier polynomial already on the cyclic four-state subgroup.
    for t in (4,6,8):
        for x in product(range(4),repeat=4):
            g = lambda i,j: (x[i]+i*j+j*j)%4
            h = [sum((x[i] if j==0 else 0)+g(i,j)-g(i,(j+1)%t)
                     for j in range(t))%4 for i in range(4)]
            q = sum((1j)**(x[i]-i) for i in range(4))
            moved = sum((1j)**(h[(i+1)%4]-i) for i in range(4))
            assert moved==1j*q
            counts["winding"]+=q!=0
    print(counts)


if __name__ == "__main__":
    run()
