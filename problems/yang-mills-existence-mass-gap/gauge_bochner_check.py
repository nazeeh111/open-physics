"""Exact controls on skew row sums at one gauge vertex."""
from fractions import Fraction as F


def check():
    trials = strict = 0
    for d in range(2, 9):
        for seed in range(1, 65):
            h = [[(i*i*seed+j*j*seed+i*j+7*i+11*j) % 23
                  for j in range(d)] for i in range(d)]
            a = [[h[i][j]-h[j][i] for j in range(d)] for i in range(d)]
            p = list(map(sum, a))
            assert sum(p) == 0
            min_norm = F(2, d)*sum(x*x for x in p)
            norm = sum(x*x for row in a for x in row)
            defect = sum((a[i][j]-F(p[i]-p[j], d))**2
                         for i in range(d) for j in range(d))
            assert min_norm + defect == norm
            trials += 1
            strict += (defect > 0)
    print("Vertex identities:", trials, "strict:", strict)


if __name__ == "__main__":
    check()
