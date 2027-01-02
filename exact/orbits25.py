"""Generate explicit permutations for the original 3999 masked coordinates."""
import sys,re,ast
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import numpy as np
from discount18 import signature
@lru_cache(None)
def admissible(g):
    s,values=signature(g)
    b,r,c=((0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1))[s]
    v=iter(values)
    mass=[[0 if (int(i>=2),j)==(b,0) or (i,j)==(r,c) else 154-next(v) for j in range(4)] for i in range(5)]
    pairs=[(i,j) for i in range(2) for j in range(4) if (i,j)!=(b,0)]
    result=[]
    for row in permutations(range(5)):
        if set(row[:2])!={0,1}: continue
        for col in permutations(range(4)):
            if col[0]!=0:continue
            if not all(mass[i][j]==mass[row[i]][col[j]] for i in range(5) for j in range(4)):continue
            block=tuple(pairs.index((i,col[j])) for i in range(2) for j in range(4) if (i,j)!=(b,0))
            def inv(p):return tuple(p.index(i) for i in range(len(p)))
            image=row+col+block+inv(row)+inv(col)+inv(block)
            w=sum(n<<(4*t) for t,n in enumerate(image))
            result.append((row,col,block,w))
    return result

def witness(g,j,p):
    if j==p:return 0
    for r,c,b,w in admissible(g):
        if 28*r[j//28]+7*c[j//7%4]+b[j%7]==p:return w
    raise AssertionError((g,j,p))

def main(table,lean,out):
    d=dict(np.load(table))
    tests=set()
    idx=0
    total=nontrivial=0
    def augment(m):
        nonlocal idx,total,nontrivial
        rows=[]
        for xs in ast.literal_eval(m[1]):
            g,r,t=d['keys'][idx]
            assert [j for j,_ in xs]==np.flatnonzero(d['flags'][idx]).tolist()
            row=[]
            for j,i in xs:
                h,a,p,q,money,u=map(int,d['selected'][i])
                assert (g,r,t)==(h,a,u)
                w=witness(h,j,p)
                row.append((j,i,w))
                total+=1
                if w:
                    tests.add((h,j,p,w))
                    nontrivial+=1
            idx+=1
            rows.append(row)
        return 'List (List Move) := '+str(rows)
    for l in range(5):
        code=(lean/f'RouteBlock{l}.lean').read_text()
        code=re.sub(r'List \(List Route\) := (.*)',augment,code)
        code=code.replace('import Routes24','import Complete24\nimport OrbitRoutes25').replace('OddCoverReplay24','OddCoverReplay25').replace('set_option maxHeartbeats 60000000','open OddCoverReplay24\nset_option maxHeartbeats 90000000').replace('RoutedBlock','GeometricBlock CommonData').replace('link','check').replace('check_sound _','check_sound CommonData _')
        (out/f'GeoBlock{l}.lean').write_text(code)
    assert idx==5661 and total==3999
    print('PASS',total,nontrivial,len(tests),sorted(tests)[0])
    code=(lean/'AllVertices24.lean').read_text().split('/--')[0]
    code=code.replace('RouteBlock','GeoBlock').replace('OddCoverReplay24','OddCoverReplay25').replace('theorem fullLinks','open OddCoverReplay24\ntheorem checked').replace('RoutedBlock','GeometricBlock CommonData').replace('addRouted','addGeometric').replace(' link',' check')
    (out/'OrbitChecked25.lean').write_text(code+'end OddCoverReplay25\n#print axioms OddCoverReplay25.checked\n')
if __name__=='__main__':
    main(*(Path(t) for t in sys.argv[1:]))
