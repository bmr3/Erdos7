"""Audit the indexing and budgets of Grouped18. No spatial bound is assumed proved."""
from collections import Counter
from pathlib import Path
from itertools import product
import re
import sys


def check(root):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rows = [tuple(int(x, 0) for x in m) for m in re.findall(
        r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(0x[\da-f]+)⟩',
        (root/'LeafData16.lean').read_text())]
    vectors = [tuple(int(x, 0) for x in m) for block in 'HIJKL' for m in re.findall(
        r'⟨⟨(\d+),(\d+),(\d+)⟩,\d+,(0x[\da-f]+)⟩', (root/f'Vector{block}17.lean').read_text())]
    bounds = {11:999997184, 151:999975870, 207:999999610}
    fields, selected, seen = [], Counter(), Counter()
    vertices, stricter = 0, 0
    for j,h,l,i,minimum,n,packed in rows:
        assert minimum >= 800000 and n in (1,280) and (n == 1 or i == 280)
        assert h != 17 or l == 17
        stage = 0 if h == 17 else 1 if l == 17 else 2
        accepted = []
        values = vectors[len(fields):len(fields)+n]
        for k in range(n):
            upper = packed if n == 1 else (packed >> (32*k)) % (1<<32)
            key = (((j*18+h)*18+l)*281+i)*280+k
            fields.append((key,minimum,upper))
            if upper > bounds[j]:
                continue
            accepted.append(k)
            marks = range(280) if (n,i) == (1,280) else [i if n == 1 else k]
            label = 'unmarked' if len(marks) == 280 else 'fixed' if n == 1 else 'array'
            selected[j,stage,label] += 1
            for x,y,p in product(range(16) if h == 17 else [h], range(16) if l == 17 else [l], marks):
                seen[j,x,y,p] += 1
        if n == 280:
            for t in range(140):
                costs = [z >> (64*t + 21) & ((1<<37)-1) for _,_,_,z in values]
                # In vectors17.py the largest of all 280 costs is the common
                # bill before credits. A selected mark needs the tighter high
                # threshold only if its own allowance is below that bill.
                b = max(costs)
                affected = sum(costs[k] < b for k in accepted)
                vertices += int(affected > 0)
                stricter += affected
    assert [v[:3] for v in vectors] == fields
    assert len({a for a,_,_ in fields}) == len(fields)
    assert len(rows) == 107 and len(fields) == 1502
    assert all(seen[u] == 1 for u in product(bounds,range(16),range(16),range(280)))
    assert len(seen) == 3*16*16*280
    assert (vertices,stricter) == (189,50130)
    print(len(rows), 'records;', len(fields), 'unique fields;', len(seen), 'unique assignments')
    print('j stage kind columns')
    for key,value in sorted(selected.items()):
        print(*key,value)
    print(sum(selected.values()), 'admissible columns;', 140*sum(selected.values()), 'vertex bounds')
    print('For the five 280-column rows, using maximum stored costs as trial budgets')
    print(vertices, 'affected vertices;', stricter, 'tightened thresholds')
    return selected


if __name__ == '__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'Lean')
