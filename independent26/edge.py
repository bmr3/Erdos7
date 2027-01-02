import sys
from pathlib import Path
import numpy as np
from emit import P, out
def edgebook(x,t):
    r=[]
    for a in [0,1]:
        k=0
        for u in range(12):
            n=1+t//6+(t//3%2)*(u+1)+t%3
            w=(1 if x else 4) if u==0 else 4 if u==1 else 2
            k+=w*P[n+a*(u+1)]<<(4992*u)
        r.append(k)
    return r
def base():
    return '''namespace Border26
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
set_option Elab.async false
'''
text='import Border26\n'+base()
for x in [0,1]:
    text+=f'def T{x} (t : Nat) : Nat × Nat :=\n'
    for t in range(12):
        k,l=edgebook(x,t)
        text+=f'  if t == {t} then ({hex(k)}, {hex(l)}) else\n'
    text+='  (0,0)\n'
text+='def T : Book := fun x => if x then T1 else T0\n'
text+='theorem tableOK : ∀ x : Bool, (List.range 12).all (tab T x) = true := by decide +kernel\n'
(out/'Book26.lean').write_text(text+'end Border26\n')
dct=dict(np.load(sys.argv[3]))
assert (dct['keys'][:39,0]==0).all()
reps=[0,3,4,7,8,10,11,12,56,59,60,63,64,66,67,68,84,87,88,91,92,94,95,96]
def cap(j,b):
    k=0
    for u in range(12):
        A=dct['corners'][:39,b,j] if u==0 else dct['columns'][:39,b,j%28,u-1]
        den=20*(6 if u==0 else 18 if u==1 else 3**(u+1))
        for i,v in enumerate(A):
            k+=int(v)*den<<(128*(39*u+i))
    return k
for j in reps:
    text='import Book26\n'+base()
    for b in range(2):
        name=f'J{j}B{b}'
        text+=f'def D{name} : Nat := {hex(cap(j,b))}\n'
        text+=f'theorem paid{name} : verify (OddCoverShape.decodeV16 {j}) {b} T D{name} = true := by decide +kernel\n'
    (out/f'Edge26x{j:02}.lean').write_text(text+'end Border26\n')
