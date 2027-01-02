"""Emit raw certificate addresses, orbit words and the scalar inequalities."""
from pathlib import Path
import re,sys
from itertools import permutations
out=Path(sys.argv[1])
def output(file,text):
    (out/(file+'.lean')).write_text(text)
def get(fname,what):
    return re.search('def '+what+r' : Nat := (0x[0-9a-fA-F]+)',(out/fname).read_text())[1]
def actions():
    for rows in permutations(range(5)):
        if set(rows[:2])!={0,1} or rows[2]!=2: continue
        for tail in permutations([1,2,3]):
            cols=(0,)+tail
            blocks=tuple(t-1 for t in tail)+(3,)+tuple(3+t for t in tail)
            def inv(p):return tuple(p.index(i) for i in range(len(p)))
            seq=rows+cols+blocks+inv(rows)+inv(cols)+inv(blocks)
            w=sum(n<<(4*t) for t,n in enumerate(seq))
            yield rows,cols,blocks,w
def minimal(j):
    return min((28*r[j//28]+7*c[j//7%4]+b[j%7],w) for r,c,b,w in actions())
rv=[minimal(j) for j in range(140)]
reps=sorted({r for r,_ in rv})
assert len(reps)==24
base='''namespace Gather26
open OddCoverShape OddCoverReplay24 OddCoverReplay25 OddCoverGroups OddCoverSymmetry25
open OddCoverInteger Local25
set_option maxRecDepth 50000
set_option maxHeartbeats 90000000
set_option Elab.async false
'''
t='import LocalLink25\nimport PartOrigins25\n'+base
t+='def reps : List Nat := '+str(reps)+'\n'
t+='def images : List (Nat × Nat) := '+str(rv)+'\n'
t+='def image (j : Nat) := (images[j]?).getD (0,0)\n'
t+='def rep (j : Nat) := (image j).1\n'
t+='''theorem orbitCheck : (List.range 140).all (fun j =>
    reps.contains (rep j) && passes 0 j (rep j) (image j).2) = true := by decide +kernel

theorem orbit_sound (j : Nat) (hj : j < 140) :
    rep j ∈ reps ∧ Related 0 j (rep j) := by
  have h := List.all_eq_true.mp orbitCheck j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h
  exact ⟨by simpa using h.1,passes_sound h.2⟩

def acc (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => acc f n + f n

def vertical (x b u : Nat) : Nat :=
'''
for u in range(12):
    for x in range(5 if u==0 else 1):
        D=[get(f'Test26X{x}B{b}U{u}.lean',f'DX{x}B{b}U{u}') for b in range(2)]
        cond=f'u == {u}'+(f' && x == {x}' if u==0 else '')
        t+=f'  if {cond} then (if b == 0 then {D[0]} else {D[1]}) else\n'
t+='  0\ndef horizontal (j b : Nat) : Nat :=\n'
for j in reps:
    D=[get(f'Edge26x{j:02}.lean',f'DJ{j}B{b}') for b in range(2)]
    t+=f'  if j == {j} then (if b == 0 then {D[0]} else {D[1]}) else\n'
t+='  0\n'
t+='''
def sectionValue (x b i u : Nat) := acc (fun l =>
  up (OddCoverBatch21.slot (vertical x b u) (39*l+i))
    (denX u * denY (l+1))) 8

def totalValue (x b i : Nat) := sectionValue x b i 0 +
  acc (fun u => sectionValue x b i (u+1)) 11

def verifyRows (x b i : Nat) :=
  totalValue x b i ≤? piece (atPos i b).amounts (28*x) 12

def verifyEdge (j b i : Nat) :=
  (List.range 12).all fun u =>
    decide (up (OddCoverBatch21.slot (horizontal j b) (39*u+i)) (denX u * denY 0) ≤
      piece (atPos i b).amounts j u)

def verifyTransfer (b i : Nat) :=
  let e := atPos i b
  (e.g == 0 && e.key == b && e.aux == 0 && plane e.tag == i) &&
  (List.range 140).all fun j =>
    (piece e.amounts (28*(decodeV16 j).1.val) 12 == piece e.amounts j 12) &&
    (List.range 12).all fun u => piece e.amounts (rep j) u == piece e.amounts j u

end Gather26
'''.replace('totalValue x b i ≤? piece (atPos i b).amounts (28*x) 12','decide (totalValue x b i ≤ piece (atPos i b).amounts (28*x) 12)')
output('Gather26',t)
for b in range(2):
    output(f'RowsCheck26x{b}', 'import Gather26\n'+base+f'''
theorem rowsPaid{b} : (List.range 5).all (fun x =>
  (List.range 39).all (verifyRows x {b})) = true := by decide +kernel
end Gather26
''')
    output(f'EdgeCheck26x{b}', 'import Gather26\n'+base+f'''
theorem borderPaid{b} : reps.all (fun j =>
  (List.range 39).all (verifyEdge j {b})) = true := by decide +kernel
end Gather26
''')
for b in range(2):
    groups=[list(range(k,k+3)) for k in range(0,39,3)]
    text='import Gather26\n'+base
    for group in groups:
        k=group[0]
        text+=f'theorem partial{b}g{k} : ({group} : List Nat).all (verifyTransfer {b}) = true := by decide +kernel\n'
    text+=f'theorem carried{b} : (List.range 39).all (verifyTransfer {b}) = true := by\n'
    text+='  have h : List.range 39 = '+' ++ '.join(map(str,groups))+' := by decide +kernel\n'
    text+='  rw [h]\n  simp only [List.all_append,'+','.join(f'partial{b}g{k[0]}' for k in groups)+',Bool.and_self]\nend Gather26\n'
    output(f'MoveCheck26x{b}',text)
