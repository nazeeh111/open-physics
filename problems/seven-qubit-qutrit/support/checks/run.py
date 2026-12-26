"""Exact verification for the product-basis support bounds.

Requires Python 3.11+ and a C++17 compiler with signed 128-bit
integers. Only temporary files are written. No solver is used.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rows

COUNTS = {
    8: (553, 25, 0, 5, 'daa7af0bc8587963017964aa8a7427ebc97da9d27d306894f25aa5f1cd005928'),
    9: (43549, 1290, 0, 79, 'da07955d0fb5ccab7976f4feb48c23434fc9728bab2b9e7ab5ef23336447f39d'),
    10: (4318865, 67490, 719, 2816, 'bdf9f7b375c24da44d23d7e0b2139987f72820f6be68a24e3479c286dc3f9495')
}
OUTCOMES = {
    8: Counter(size=5),
    9: Counter(size=73, more=6),
    10: Counter(size=2760, diagonal=55, ratio=1)
}
PURE = {
    12: (1, 1, 1, 2, 4, 10, 21, 35, 35),
    13: (1, 1, 1, 4, 13, 63, 116, 230, 0),
    14: (1, 2, 3, 17, 149, 1890, 1572, 896, 1),
    15: (1, 2, 4, 34, 620, 15373, 12427, 4486, 3)
}


def require(b, reason):
    if not b:
        raise ArithmeticError(reason)


def log(*a):
    print(*a, flush=True)


def compile_tools(path):
    cxx = os.environ.get('CXX', 'c++')
    for k in ['enumerate', 'reduce', 'pure']:
        subprocess.run([cxx, '-std=c++17', '-ftrapv', '-O3', str(HERE/(k+'.cpp')),
                        '-o', str(path/k)], check=True)


def counts(path, n):
    words = set()
    total = leaves = eliminated = 0
    for e in range((n+1)//2, n+1):
        for t in (0,1):
            a = subprocess.run([path/'enumerate', str(n), str(e), str(t)],
                               capture_output=True, check=True)
            k = a.stderr.decode().split()
            require(k[:4]==[str(n),str(e),str(t),'nodes'] and len(k)==11, 'branch statistics')
            total += int(k[4])
            length = a.stdout.count(b'\n')
            require(int(k[-1])==length, 'incomplete list')
            leaves += length
            b = subprocess.run([path/'reduce'], input=a.stdout, capture_output=True, check=True)
            v = b.stderr.decode().split()
            require(len(v)==6 and int(v[1])==length, 'reduction input')
            eliminated += int(v[3])
            entries = {tuple(map(int,s.split())) for s in b.stdout.splitlines()}
            require(len(entries)==int(v[5]) and all(len(s)==n for s in entries),
                    'reduction output')
            words.update(entries)
            log('branch',n,e,t,'leaves',length,'classes',len(entries))
    result = sorted(words)
    digest = hashlib.sha256(b''.join(map(bytes,result))).hexdigest()
    observed = (total,leaves,eliminated,len(result),digest)
    require(observed==COUNTS[n], ('enumeration',n,observed))
    log('length',n,'nodes, leaves, cuts, classes and digest',*observed)
    return result


def double_designs():
    """List every simple 2-(7,3,2) design on seven named points."""
    points = tuple(range(7))
    pairs = tuple(combinations(points,2))
    triples = tuple(combinations(points,3))
    base = {t:tuple(combinations(t,2)) for t in triples}
    groups = {p:[t for t in triples if p in base[t]] for p in pairs}
    need = {p:2 for p in pairs}

    def visit(taken, allowed):
        choices = {p:[t for t in groups[p] if t in allowed] for p in pairs if need[p]}
        if not choices:
            require(len(taken)==14, 'design length')
            edges = set()
            for p in pairs:
                a,b = sorted(next(x for x in t if x not in p) for t in taken if p in base[t])
                edges.add((a,b))
            require(len(edges)==21, 'repeated pair of extra points')
            return 1
        p = min(choices,key=lambda a:len(choices[a])-need[a])
        total = 0
        for group in combinations(choices[p],need[p]):
            for t in group:
                for i in base[t]:
                    need[i] -= 1
            if min(need.values())>=0:
                unused = {t for t in allowed if all(need[i] for i in base[t])}
                total += visit(taken+group,unused)
            for t in group:
                for i in base[t]:
                    need[i] += 1
        return total

    return visit((),set(triples))


def pure(path):
    d = double_designs()
    require(d==120,'design count')
    log('saturated, 14 triples',d,'designs, all with unique transitions')
    for n,expected in PURE.items():
        r = subprocess.run([path/'pure',str(n)],capture_output=True,check=True)
        m = r.stderr.decode().split()
        require(len(m)==14 and m[8::2]==['distinct','transitions','remaining'], 'pure output')
        require(not r.stdout and m[11]==m[13]=='0', 'unresolved pure pattern')
        observed = tuple(map(int,m[:8]+[m[9]]))
        require(observed==expected, ('pure count',n,observed))
        log('unsaturated',n, 'prefixes by length and distinct final arrays',*observed)


def verify(cases, data, direct=None):
    hist = Counter()
    for n,S in sorted(cases.items()):
        output = Counter(rows.check(w,data) for w in S)
        require(output==OUTCOMES[n], ('outcomes',n,output))
        log('cross tests',n,dict(output))
        if direct:
            for j,w in enumerate(S):
                hist[direct.certify(w,data)] += 1
                if (j+1)%400==0:
                    log('Pauli replay',n,j+1)
    labels = {rows.label(w) for w in cases[10]}
    require(set(data)=={'plans','strict','last'}, 'certificate fields')
    require(len(data['plans'])==302 and set(data['plans'])<=labels,'chart list')
    require(len(data['strict'])==55 and set(data['strict'])<=labels,'separator list')
    if direct:
        require(hist==Counter(exception=1,dimension=2844,separation=55), 'independent replay')
        log('Pauli replay',dict(hist))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--direct',action='store_true',help='also use all 211 signed shifts')
    args = ap.parse_args()
    audit = None
    data = json.loads((HERE/'steps.json').read_text())
    if args.direct:
        sys.path.insert(0,str(HERE.parent/'audit'))
        import direct
        require(direct.read()==data,'different certificates')
        audit = direct
    with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        root = Path(tmp)
        compile_tools(root)
        pure(root)
        S = {n: counts(root,n) for n in (8,9,10)}
    verify(S,data,audit)
    log('Verified support exclusions through 10 and through 15 under purity.')


if __name__ == '__main__':
    main()
