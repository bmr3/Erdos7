#!/usr/bin/env python3
"""Generate the 108 integer layer witnesses. Uses only the standard library."""
from pathlib import Path
from itertools import product
import sys
out=Path(sys.argv[1] if len(sys.argv)>1 else '.')
out.mkdir(parents=True,exist_ok=True)
W=0x36800000afc00002af00000d9800002a800000ae8000035600000ac400002a600000fa000002d100000c1c00003e800000fa0000035d00000fa000
rate=216196296
def layer(u,v):
    cells=[z for z in range(20) if z not in [1,8,12,16]]
    def row(p,z):return int(p%140//28==z//4)
    def col(p,z):return int(p%28//7==z%4)+int(p%7==z%4+3*(z>=8))
    def score(p,z):return int(p//140==int(z>=8))+row(p,z)+col(p,z)
    d=(u+1)*(v+1)
    den=(6 if u==0 else 18 if u==1 else 3**(u+1))*(20 if v==0 else 5**(v+1))
    cap=[0]*20
    for r in range(140):
        vec=[]
        for idx,z in enumerate(cells):
            w=(W>>(30*idx+10))%1024
            fac=(4-row(39,z)-2*row(49,z) if u==0 else 4 if u==1 else 2)*(16-col(39,z)-4*col(49,z) if v==0 else 4)
            n=1+score(187,z)+u*row(r,z)+v*col(r,z)
            def price(h):return fac*((rate*w*max(n+h-2,0)+999)//1000)
            vec.append((z,price(0),price(1),price(d-1),price(d)))
        s=sum(b for z,b,e,f,g in vec)
        t=max(f-b for z,b,e,f,g in vec)
        for z,b,e,f,g in vec:
            cap[z]=max(cap[z],(s+max(g-b,e-b+t)+den-1)//den)
    return sum(v<<(64*j) for j,v in enumerate(cap))
base='''import Direct25
namespace OddDirect25
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000
set_option Elab.async false
'''
for u in range(12):
    t=[layer(u,v) for v in range(9)]
    bodies=''.join(f'theorem ok{u}_{v} : checks tight {u} {v} (table{u}[{v}]?.getD 0) = true := by decide +kernel\n' for v in range(9))
    chain=', '.join(f'ok{u}_{v}' for v in range(9))
    (out/f'DirectPiece{u}x25.lean').write_text(base+f'''
def table{u} : List Nat := [{','.join(hex(n) for n in t)}]
{bodies}
theorem band{u} : (List.range 9).all (fun v => checks tight {u} v (table{u}[v]?.getD 0)) = true := by
  rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide]
  simp only [List.all_cons, {chain}, List.all_nil, Bool.true_and]
end OddDirect25
''')
mods=''.join(f'import DirectPiece{i}x25\n' for i in range(12))
tabs=', '.join(f'table{i}' for i in range(12))
branches='\n'.join(f'  · subst u; exact band{i}' for i in range(12))
cases=' ∨ '.join(f'u = {i}' for i in range(12))
spelling=' | '.join('hu' for _ in range(12))
def generate(imports):
 return ('import Link25\n'+imports+base.split('\n',1)[1])+f'''
def tables25 := [{tabs}]

theorem gridReady : ∀ u < 12, band tight u (tables25[u]?.getD []) = true := by
  intro u h
  have hc : {cases} := by omega
  rcases hc with {spelling}
{branches}

theorem tightFits : fits tight tables25 1989939193 = true := by decide +kernel

theorem tightPaid : secondSum tight ≤ 1989939193 :=
  complete gridReady tightFits

end OddDirect25
#print axioms OddDirect25.tightPaid
'''
(out/'Tight25.lean').write_text(generate(mods))
