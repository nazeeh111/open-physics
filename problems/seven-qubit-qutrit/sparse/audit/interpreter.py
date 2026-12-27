"""Read the verified tori and replay the elimination hints without the search code."""
from collections import Counter
from linear import Ring, lattice, inside, normal, rowbasis
from tori import require, DATA


def branch(H, v):
    return lattice(H+(v,))


def discard(M, sites):
    return [{k: v for k, v in row.items() if k[0] not in sites} for row in M]


class Reader:
    def __init__(self, j, k, script, terminal):
        self.j, self.k = j, k
        S = DATA['sets'][j]
        (entry,) = [r for i, h, *r in DATA['charts'] if (i, h) == (j, k)]
        p, m, X = entry
        self.chart = p, m, {s: (tuple(row[1:]), row[0]) for s, row in zip(S, X)}
        self.ops = iter(script)
        self.count = Counter()
        self.terminal = terminal

    def run(self):
        A = Ring(self.chart, ())
        self.walk((), A.initial(), [])
        require(next(self.ops, None) is None, 'unconsumed instructions')
        return self.count

    def walk(self, L, state, covered):
        self.count['visits'] += 1
        if inside(L, covered):
            require(next(self.ops) == ['covered'], 'missing previous case')
            self.count['previous'] += 1
            return
        ring = Ring(self.chart, L)
        M, Z, D = state
        while True:
            cmd, *args = next(self.ops)
            if cmd == 'c':
                M = list(filter(bool, map(ring.collect, M)))
                Z = list(map(ring.collect, Z))
            elif cmd in ('r', 'a'):
                T = rowbasis(M)
                M = T if cmd == 'r' else sorted(T+M, key=len)
            elif cmd == 'p':
                M, Z, D = ring.pivots(M, Z, D, args[0])
            elif cmd == 'zero':
                eliminated = set(args[0])
                require(eliminated <= D, 'deletion')
                for i in eliminated:
                    ring.force(i, M, covered)
                M, Z = discard(M, eliminated), discard(Z, eliminated)
                D = D-eliminated
            elif cmd == 'branch':
                i, Hs = args
                require(i in D, 'branch variable')
                for h in Hs:
                    H = lattice(tuple(map(tuple, h)))
                    require(H is not None and all(len(v) == len(ring.zero)+1 for v in h),
                            'valid phase branch')
                    self.walk(H, (M, Z, D), covered[:])
                    covered.append(H)
                ring.force(i, M, covered)
                M, Z = discard(M, {i}), discard(Z, {i})
                D = D-{i}
            elif cmd == 'factor':
                h, rows = args
                h = tuple(h)
                require(len(h) == len(ring.zero)+1 and h[-1] in (0, 1), 'factor format')
                H = branch(L, h)
                self.walk(H, (M, Z, D), covered[:])
                if H is not None:
                    covered.append(H)
                M = M+[ring.quotient(M[i], h) for i in rows]
            elif cmd == 'square':
                q = tuple(args[0])
                require(len(q) == len(ring.zero)+1, 'square length')
                require(not any(normal(L, q)) and all(not a % 2 for a in q),
                        'square identity')
                t = tuple(a//2 for a in q[:-1])
                require(not q[-1] and any(t), 'nontrivial square')
                require(not any(t[ring.p:]) or not any(t[:ring.p]), 'separate magnitudes')
                for v in ([0] if any(t[ring.p:]) else [0, 1]):
                    self.walk(branch(L, t+(v,)), (M, Z, D), covered[:])
                return
            else:
                require(cmd in ('dimension', 'parity', 'cell', 'support', 'end', 'self'),
                        ('invalid instruction', cmd))
                if cmd == 'dimension':
                    require(len(D) < 2, cmd)
                elif cmd == 'parity':
                    require(ring.parity(Z), cmd)
                elif cmd in ('cell', 'support'):
                    require(ring.test_rows(Z, D), cmd)
                elif cmd == 'self':
                    require(self.j == 7 and ring.five_term(), cmd)
                else:
                    require(args == [self.count['end']], 'terminal order')
                    self.terminal(self.j, self.k, args[0], ring, M, Z, D, covered)
                self.count[cmd] += 1
                return
