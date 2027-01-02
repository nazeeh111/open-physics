"""Check the simultaneous strip bound and the arbitrary grouping formula."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from strip_trials import assign_strip, squared_binary, exponent, regroup_worst, powers_leq
from pair_partition import check


def gap_vertices(d,q):
    n = d*q
    m = n//2
    order = ((list(range(d))*(q//2)+list(reversed(range(d)))*(q//2)) if not q%2 else
             list(reversed(range(d)))*(q//2)+list(range(d))+list(reversed(range(d)))*(q//2))
    counts = [[0]*d]
    for z in order:
        u = counts[-1].copy()
        u[z] += 1
        counts.append(u)
    trials = 0
    for a in range(0,m+1):
        for b in range((n+1)//2,n+1):
            if a == b:
                continue
            if q%2 and not any(abs(2*x-n)<d for x in (a,b)):
                # Two noncentral positions require the signed-selection
                # restriction in the proof and are tested separately.
                continue
            v = sorted([s*(2*b-n)+t*(n-2*a)-q*(b-a)
                        for s,t in zip(counts[a],counts[b])])
            check(sum(v)==0,"bad zero-mean vertex")
            for p in range(1,d//2+1):
                lhs = max(sum(v[-p:]),-sum(v[:p]))
                den = n + (d-2*p if q%2 else 2*p)
                check(lhs*den <= 2*q*p*(d-p)*(b-a),"vertex violates bound")
                trials += 1
    return trials


def rational_examples(d,q,rng):
    n = d*q
    for _ in range(4):
        roots = [(rng.randrange(-7,8),rng.randrange(-3,4),10)
                 for j in range(n)]
        groups = assign_strip(roots,d)
        scores = squared_binary(roots,groups)
        for p,cost in enumerate(scores,1):
            r = exponent(d,q,p)
            check(cost**r.denominator <= Q(17,3)**(2*r.numerator),
                  "missed simultaneous strip guarantee")
    return 4


def exact_witness(d,q,p):
    n = d*q
    i = d*(q//2)+p
    M = max(i,n-i)
    # Rational real sites whose endpoint ratio is 2^unit, unit small.
    base = Q(50*M+1,50*M)
    def root(k):
        r = base**k
        x = (1-r)/(1+r)
        return (x.numerator,0,x.denominator)
    roots = [root(n-i)]*i + [root(-i)]*(n-i)
    packets = assign_strip(roots,d)
    power = 2*M*exponent(d,q,p)
    check(power.denominator==1,"noninteger witness exponent")
    check(squared_binary(roots,packets)[p-1] == base**power.numerator,
          "exact witness")
    return 1


def group_partitions(ids,sizes):
    if not sizes:
        yield []
        return
    for choice in combinations(ids,sizes[0]):
        rest = tuple(t for t in ids if t not in choice)
        for further in group_partitions(rest,sizes[1:]):
            yield [choice]+further


def direct_grouping(roots,packets,sizes):
    ratios = [Q((c-a)**2+b*b,(c+a)**2+b*b) for a,b,c in roots]
    values = [prod(ratios[i] for i in packet) for packet in packets]
    den = max(prod(values),Q(1))
    tests = 0
    worst = Q(1)
    for arrangement in group_partitions(tuple(range(len(packets))),sizes):
        num = prod(max(Q(1),prod(values[j] for j in block))
                   for block in arrangement)
        worst=max(worst,num/den)
        tests+=1
    check(regroup_worst(roots,packets,[sizes])==worst,"grouping mismatch")
    return tests


def sign_checks():
    tests = 0
    for d in range(2,13):
        for p in range(1,d//2+1):
            for selection in combinations(range(d),p):
                u = [0]
                for j in range(d):
                    u.append(u[-1]+d*int(j in selection)-p)
                check(max(u)-min(u)<=p*(d-p),"prefix range")
                for sign in (1,-1):
                    a = max(sign*v for v in u)
                    b = max(-sign*v for v in u)
                    if a > b:
                        check(2*b <= p*(d-p),"noncentral coefficient")
                    else:
                        check(a+b <= p*(d-p),"central averaging")
                    tests+=1
    return tests


def power_checks():
    rng = Random(127)
    for i in range(2500):
        x,y = (1+Q(rng.randrange(200),rng.randrange(1,200)) for _ in range(2))
        a,b = rng.randrange(1,51),rng.randrange(1,51)
        if i%5==0:
            x,y = Q(3,2)**b,Q(3,2)**a
        elif i%5==1:
            x = Q(2**180+1,2**180)
            y = Q(2**181+1,2**181)
        elif i%5==2:
            x = 2**rng.randrange(1,24)
            y = 2**rng.randrange(1,24)
        require = powers_leq((x,Q(a)),(y,Q(b)))
        check(require==(x**a<=y**b),"power comparison")
    return 2500


def main():
    print("power comparisons",power_checks())
    print("signed prefix tests",sign_checks())
    print("two-position vertex bounds",sum(gap_vertices(d,q)
          for d in range(2,20) for q in range(1,9)))
    rng=Random(2119)
    print("rational inputs",sum(rational_examples(d,q,rng)
          for d in range(2,13) for q in range(1,8)))
    print("exact witnesses",sum(exact_witness(d,q,p)
          for d in range(2,10) for q in range(1,6) for p in range(1,d//2+1)))
    total=0
    for q in (1,2,3,4):
        for sizes in [(1,2,3),(2,2,2),(2,3,2),(2,2,2,2),(4,3)]:
            d=sum(sizes)
            roots=[(rng.randrange(-7,8),rng.randrange(-2,3),10)
                   for j in range(q*d)]
            packets=assign_strip(roots,d)
            total+=direct_grouping(roots,packets,sizes)
    print("enumerated groupings",total)
    print("passed")


if __name__ == "__main__":
    main()
