"""Independent integer check of the order-four example in Paper 1."""
from itertools import permutations,product
from math import gcd,prod
from functools import reduce
from collections import Counter
from pathlib import Path
import json
import sys

def mon(rows):
    return tuple(sorted(4*r+c for c,r in enumerate(rows)))

def second(F):
    images = []
    for i,j in product(range(16),repeat=2):
        out = Counter()
        for m,w in F.items():
            if i not in m:continue
            t=list(m)
            a=t.count(i)
            t.remove(i)
            if j not in t: continue
            b=t.count(j)
            t.remove(j)
            out[tuple(t)] += w*a*b
        images.append(dict(out))
    return images

def rank(rows):
    pivots={}
    for x in rows:
        v=x.copy()
        while v:
            t=min(v)
            if t not in pivots:
                pivots[t]=v
                break
            r=pivots[t]
            w={u:r[t]*v.get(u,0)-v[t]*r.get(u,0) for u in v.keys()|r.keys()}
            g=reduce(gcd,w.values(),0) or 1
            v={u:z//g for u,z in w.items() if z}
    return len(pivots)

def verify():
    P={mon(rows):1 for rows in permutations(range(4))}
    target=second(P)
    assert len(target)==256 and rank(target)==36
    assert second({(3,3,3,3):1})[3*16+3]=={(3,3):12}
    singles={}
    for signs in product((1,-1),repeat=3):
        s=(1,*signs)
        pol={mon(rows):prod(s[a] for a in rows) for rows in product(range(4),repeat=4)}
        singles[s]=second(pol)
        assert rank(singles[s])==6
    all_rows=sum(singles.values(),[])
    assert rank(all_rows)==42
    out=[]
    for s in singles:
        left=[row for k,group in singles.items() if k!=s for row in group]
        a,b=rank(left),rank(left+target)
        assert a==b==42
        out.append(dict(omitted=list(s),rank=a,rank_with_target=b))
    return dict(field='Q',method='integer row elimination',ordered_pairs=256,diagonal_test=12,permanent=36,per_product=6,all_eight=42,seven=out)
if __name__ == "__main__":
    sys.stdout.buffer.write((json.dumps(verify(), indent=2) + "\n").encode("utf-8"))
