"""Propose row transpositions. Lean checks the geometry and all amount words."""
from pathlib import Path
from itertools import product
import re,sys

root, out = map(Path, sys.argv[1:3])

def reserve(n):
    pat = r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(0x[\da-f]+)⟩'
    return [tuple(int(q,0) for q in m) for m in re.findall(pat,(root/(n+'Reserve13.lean')).read_text())]

def middle():
    keys = re.findall(r'⟨⟨(\d+),\d+,\d+⟩,\d+,0x[\da-f]+⟩',(root/'VectorA17.lean').read_text())
    for key in map(int,keys):
        yield key//39200, key//140%280, key%140, 17,17,280,0

def hops(t):
    s,j,v,h,l,i,w = t
    b,x,y=[(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)][s]
    cells = [(r,c) for r,c in product(range(5),range(4))
             if (int(r>=2),c)!=(b,0) and (r,c)!=(x,y)]
    rates = {z: ((w>>(30*k)) % (1<<30), k==h, k==l) for k,z in enumerate(cells)}
    first = {}
    steps = []
    for r in range(5):
        key = (r>=2, v//28==r, j%140//28==r, i<280 and i%140//28==r,
               tuple(rates.get((r,c)) for c in range(4)))
        if key in first:
            steps.append((first[key],r))
        else:
            first[key]=r
    return steps

sources = dict(Mid=list(middle()), Main=sum([reserve(f'Ordinary{i}') for i in range(5)],[]),
               Leaf=reserve('Projection')+reserve('Terminal'))
if list(map(len, sources.values())) != [209,1900,107]:
    raise ValueError("Unexpected source dimensions")
for f,es in sources.items():
    data = [hops(e) for e in es]
    nums = [sum((a+1)<<(3*b) for a,b in pairs) for pairs in data]
    print(f,len(es),sum(map(len,data)),sum(map(len,data))*28)
    text = '''import RowTerms27
namespace Later27
set_option maxRecDepth 60000
set_option maxHeartbeats 13000000
set_option Elab.async false
'''
    for i in range(0,len(nums),100):
        text+=f'def plan{f}{i//100} : List ℕ := {nums[i:i+100]}\n'
    text+=f'def plan{f} := ' + ' ++ '.join(f'plan{f}{i//100}' for i in range(0,len(nums),100))+'\n'
    text+='end Later27\n'
    (out/f'Plan{f}27.lean').write_text(text)
