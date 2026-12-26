"""Generate a suggested permutation for the exact cancellation checker.

A wrong routing plan cannot prove a false identity. Lean proves that
any controls preserve evaluation and checks every carried coefficient.
"""
from __future__ import annotations
from collections import defaultdict
from pathlib import Path
import argparse
import random

WIDTH = 224
ORIGIN = 1 << 159
MOD = 1 << 64


def require(t, reason):
    if not t:
        raise ValueError(reason)


def steps(n):
    require(n>=1,'length must be positive')
    up = [1 << i for i in range((n-1).bit_length())]
    return up + up[-2::-1]


def schedule(p):
    """p[i] is the output slot for input i."""
    n = len(p)
    spans = steps(n)
    require(sorted(p) == list(range(n)), 'permutation')
    commands = [0]*n

    def connect(perm, depth, offset):
        size = len(perm)
        if size <= 1:
            return
        if size == 2:
            commands[offset] |= perm[0] << depth
            return
        reverse = [0]*size
        for i,x in enumerate(perm):
            reverse[x] = i
        color = [-1]*size
        for start in ([size-1] if size%2 else []) + list(range(size)):
            if color[start] != -1:
                continue
            color[start] = 0
            stack = [start]
            while stack:
                i = stack.pop()
                other = 1-color[i]
                others = []
                if (i ^ 1) < size:
                    others.append(i^1)
                if (perm[i] ^ 1) < size:
                    others.append(reverse[perm[i]^1])
                for j in others:
                    if color[j] == -1:
                        color[j] = other
                        stack.append(j)
                    require(color[j] == other, 'bad cycle')
        stride = 1 << depth
        last = len(spans) - depth - 1
        half = [[-1]*((size+1)//2),[-1]*(size//2)]
        for i,v in enumerate(perm):
            c = color[i]
            half[c][i//2] = v//2
            if not (i&1):
                commands[offset+i*stride] |= c << depth
            if not (v&1):
                commands[offset+v*stride] |= c << last
        connect(half[0], depth+1, offset)
        connect(half[1], depth+1, offset+stride)

    connect(p,0,0)
    check = list(range(n))
    for step,d in enumerate(spans):
        for i,bits in enumerate(commands):
            if (bits >> step) & 1:
                require(i+d<n and not (i & d), 'bad endpoint')
                check[i],check[i+d] = check[i+d],check[i]
    require(all(p[x] == i for i,x in enumerate(check)), 'bad routing')
    return commands,spans


def pack(values):
    return int.from_bytes(b''.join(v.to_bytes(28,'little') for v in values),'little')


def lean_num(name, values, chunk=256):
    assert len(values)%chunk==0
    lumps = ['0x'+format(pack(values[i:i+chunk]),'x') for i in range(0,len(values),chunk)]
    return f'def {name} : ℕ := collect {WIDTH*chunk} [\n  '+',\n  '.join(lumps)+']\n'



def smoke():
    rng=random.Random(55413)
    for size in list(range(1,129))+[355,777,1024,2794,13000]:
        for j in range(5 if size<1000 else 1):
            p=list(range(size))
            rng.shuffle(p)
            schedule(p)
    print('uneven routing passed',flush=True)


def flip(k,which):
    def exchange(value,d,mask):
        delta=(value^(value>>(4*d)))&mask
        return value ^ delta ^ (delta<<(4*d))
    if which&1:
        k=exchange(k,1,0xf0 | 0xf0000 | 0xf0000000 | (15<<40))
    if which&2:
        k=exchange(k,3,0xfff000)
        k=exchange(k,1,15<<52)
    return k


def orbit(k):
    return min((flip(k,i),i) for i in range(4))


def collect_terms(terms):
    result=defaultdict(int)
    for k,x in terms:
        code,action=orbit(k)
        result[code]+=x
    return [(k,-x) for k,x in sorted(result.items()) if x]


def term_source(terms):
    words=[]
    for k,x in terms:
        require(0<=k<MOD and -ORIGIN<=x<ORIGIN,'term too large')
        words.append(k+((x+ORIGIN)<<64))
    return words


def pieces(units, width, n):
    base=1<<width
    require(all(0<=v<base for v in units),'input digit')
    b=width//8
    require(width==8*b,'whole bytes')
    data=b''.join(v.to_bytes(b,'little') for v in units)
    return [int.from_bytes(data[i:i+n*b],'little') for i in range(0,len(data),n*b)]


def literal(seq):
    return '[\n  '+',\n  '.join(hex(x) for x in seq)+']'


def write_series(name,ts,chunk=128):
    v=pieces(term_source(ts),224,chunk)
    return f'def {name} : Batch := ⟨{len(ts)}, collect {224*chunk} {literal(v)}⟩\n'


def propose(terms):
    n=len(terms)
    require(n>=1,'empty list')
    signed=[orbit(k) for k,c in terms]
    order=sorted(range(n),key=lambda x:signed[x][0])
    perm=[None]*n
    bal=0
    for j,i in enumerate(order):
        perm[i]=j
        bal+=terms[i][1]
        require(-ORIGIN<=bal<ORIGIN,'running sum')
        if j+1==n or signed[i][0]!=signed[order[j+1]][0]:
            require(not bal,('mismatch',signed[i][0],bal))
    sw,ds=schedule(perm)
    bits=[(x<<2)|s[1] for x,s in zip(sw,signed)]
    for i in range(n-1):
        if signed[order[i]][0]==signed[order[i+1]][0]:
            bits[i]|=1<<(2+len(ds))
    return bits,ds


def write_plan(name,terms):
    bits,ds=propose(terms)
    v=pieces(bits,40,256)
    return f'def {name} : Plan := ⟨{literal(v)},\n  {ds}⟩\n'


if __name__=='__main__':
    smoke()
