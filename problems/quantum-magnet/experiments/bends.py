"""Verify local, trapped vote errors on the actual folded and toric check lists.

No thermal histories are used. Each example changes one specified parity and
has no move of strictly lower energy. Rotating the order of the sweep therefore
does not help on that input. The large-size probability argument is on paper.
"""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import hashlib
import json
import contacts as c


def clean_tracks(axis):
    """Take one interior line in every six consecutive ordinary rows or columns."""
    return [(a+3) % len(axis) for a in range(len(axis))
            if not any(axis[(a+j) % len(axis)][1] for j in range(6))]


def traps(grid, basis, votes):
    # For X votes use physical Z errors. For Z votes use physical X errors.
    rows = [grid.stars,grid.faces][basis]
    n = len(grid.where)
    touch = c.transpose(rows,n)
    seen = c.transpose(votes,n)
    assert min(map(len,touch)) >= 2
    places = grid.corners if basis == 0 else grid.sites

    def point(u):
        return places[u][:2]

    def turn(u, direction):
        x,y = point(u)
        # Move one star along y, or one face along x, using a vertical edge.
        f = grid.cell(x,y-(direction < 0)) if basis == 0 else grid.cell(x+(direction > 0),y)
        options = [q for q,pivot in grid.edges[2*f] if u in touch[q]]
        assert len(options)==1
        q, = options
        assert len(touch[q])==2 and not seen[q]
        return q

    transverse = clean_tracks(grid.axis[1-basis])
    assert transverse
    lengths = Counter()
    sample = {}
    for vote in range(len(votes)):
        for v in transverse:
            f = grid.cell(vote,v) if basis == 0 else grid.cell(v,vote)
            q = min(q for q,pivot in grid.edges[2*f+1] if vote in seen[q])
            assert seen[q] == {vote}
            ends = defaultdict(list)
            for u in sorted(touch[q]):
                ends[point(u)].append(u)
            assert len(ends)==2
            side = max(ends.values(),key=len)
            word = [q,turn(side[0],1)]
            if len(side)==2:
                word.append(turn(side[1],-1))
            assert len(word)==len(touch[q]) in (2,3)
            # Recompute the full syndrome, vote and every potentially lowering move.
            faults = c.xor_words(touch[i] for i in word)
            assert len(faults)==len(word)
            assert c.xor_words(seen[i] for i in word)=={vote}
            use = Counter(i for u in faults for i in rows[u])
            assert max(use.values())==1
            assert all(len(touch[i])-2*k >= 0 for i,k in use.items())
            # A move of the opposite Pauli type starts with zero violations.
            # A Y move costs the sum of the two single-type changes.
            lengths[len(word)]+=1
            sample.setdefault(str(len(word)),dict(vote=vote,transverse=v,
                                                   word=word,violations=sorted(faults)))
    assert sum(lengths.values()) == len(votes)*len(transverse)
    return dict(votes=len(votes),tracks=len(transverse),counts=sorted([k,v] for k,v in lengths.items()),
                example=sample)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    devices={}
    for name,m,base,rev,flat in [("folded",2,1,False,None),("reversed",2,1,True,None),
                                 ("all_plus",2,1,False,True),("all_minus",2,1,False,False),
                                 ("toric",0,93,False,None)]:
        grid=c.Device(m,base,reverse=rev,flat=flat)
        grid.prune()
        a,b=grid.logical()
        data=dict(X=traps(grid,0,a),Z=traps(grid,1,b))
        devices[name]=data
        print(name,data['X']['counts'],data['Z']['counts'],flush=True)
    result=dict(sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in (Path(__file__),Path(c.__file__))},devices=devices)
    target=c.ROOT/"runs"/"bends.json"
    if args.record:
        temp=c.ROOT/"work"/"bends.new"
        temp.write_text(json.dumps(result,indent=2)+"\n")
        temp.replace(target)
    else:
        assert result==json.loads(target.read_text())


if __name__=="__main__":
    main()
