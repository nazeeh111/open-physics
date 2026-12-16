"""Deterministic anchor geometry and one-interface commutator controls."""
from itertools import product


def internal(j, x):
    steps = []
    for i in reversed(range(j)):
        for k in range(x[i]):
            y = list(x)
            y[:i+1] = [0]*i+[k]
            steps.append((i, j, *y))
    assert len(steps) == len(set(steps))
    return steps


def crossing(i, x):
    steps = []
    y = [0]*4
    for j in range(4):
        if j != i:
            for k in range(x[j]):
                y[j] = k
                for side in (0, 1):
                    for face in internal(j, tuple(y)):
                        steps.append((side, *face))
                steps.append((2, i, j, *y))
            y[j] = x[j]
    assert len(set(steps)) == len(steps)
    return len(steps)


def cross(a,b):
    x,y,z=a
    i,j,k=b
    return y*k-z*j,z*i-x*k,x*j-y*i


def vector_sum(*args):
    return tuple(sum(e) for e in zip(*args))


if __name__ == "__main__":
    count = faces = 0
    for q in (2, 3, 4, 6):
        for i in range(4):
            for x in product(*(range(q) if j!=i else range(1) for j in range(4))):
                count += 1
                faces += crossing(i,x)
    tests = missing = 0
    vectors = list(product((-1,0,1), repeat=3))
    for i,j,k in product(range(0,27,3), range(0,27,2), range(0,27,5)):
        v,w,a,b=vectors[i],vectors[j],vectors[k],vectors[(i+j+k)%27]
        residual=vector_sum(v,w,a,b)
        assert cross(v,w) == vector_sum(cross(v,residual), cross(a,v), cross(b,v))
        missing += cross(v,w) != cross(v,residual)
        tests += 1
    assert missing
    print(count, "anchor lists,",faces,"faces,",tests,"commutator identities,",missing,"ignored side failures")
