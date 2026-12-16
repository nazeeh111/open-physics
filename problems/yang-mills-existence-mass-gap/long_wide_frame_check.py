"""Exact cap and averaged subinterval inequalities, including huge uncapped lengths."""
def up(a,b):
    return (a+b-1)//b
def check(W,w):
    m=up(W,w)
    assert W<=m*w<=2*W
    size=(3*W)//4-up(W,4)+1
    fail=size//2+1
    assert 8*fail>=W
    if W<2000:
        intervals=[i*w for i in range(m-1)]+[W-w]
        assert intervals==sorted(set(intervals))
        assert intervals[0]==0 and intervals[-1]+w==W
        assert all(b-a<=w for a,b in zip(intervals,intervals[1:]))
    c=(w-1)//32
    bad=up(fail-c*m,w+1-c)
    assert 64*bad>=m
    # If an omitted dyadic has length u, the entire tail is 2/u.
    u=1<<w.bit_length()
    assert 2*w<=2*u
    return m>1

if __name__=='__main__':
    trials=capped=0
    for w in range(8,75):
        for W in list(range(w,6*w+3))+[101*w-1,101*w+1,10**300+3*w]:
            trials+=1
            capped+=check(W,w)
    print('interval schedules and capped cases',trials,capped)
    # q^2 <= beta W, W<=beta/64 forces q>=4W and 2q<=beta.
    count=0
    for beta in range(512,20000,13):
        for W in (8,beta//64,max(8,beta//113)):
            q=1<<(((beta*W).bit_length()-1)//2)
            assert 4*W<=q and 8*q<=beta
            assert q*q<=beta*W<4*q*q
            count+=1
    print('integer q cases',count)
