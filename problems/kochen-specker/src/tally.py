"""Ordinary generating function for multisets of connected structures."""
import sys,math,collections
def tally(files):
    count=collections.Counter()
    for f in files:
        for line in open(f):
            tag,n,b,c=line.split()
            assert tag=='C'
            count[int(n),int(b)]+=int(c)
    lim=max(i for i,j in count)
    T={(0,0):1}
    for (n,b),c in sorted(count.items()):
        for (i,j),d in list(T.items()):
            for k in range(1,1+(lim-i)//n):
                q=(i+k*n,j+k*b)
                T[q]=T.get(q,0)+d*math.comb(c+k-1,k)
    for n in range(3,lim+1):
        s=sum(v for (i,j),v in T.items() if i==n)
        print(n,s,' '.join('%s=%s'%(j,v) for (i,j),v in sorted(T.items()) if i==n))
if __name__=='__main__':tally(sys.argv[1:])
