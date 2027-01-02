import re,sys
from pathlib import Path
import numpy as np
src=Path(sys.argv[1])
out=Path(sys.argv[2])
text=(src/'PriceData21.lean').read_text().split('private def quoted154')[1].split('def price')[0]
P=[int(w,16) for w in re.findall('0x[0-9a-fA-F]+',text)]
assert len(P)==141,len(P)
N=np.array([[(w>>(128*i))%(1<<128) for i in range(39)] for w in P],dtype=np.int64)
cells=[(i,c,4*(i>=2)+c-1) for i in range(5) for c in range(4) if not (i<=2 and c==0)]
assert len(cells)==17
s=np.arange(140)[:,None];r,c,d=np.array(cells).T
def book(u):
    vals=[]
    for t in range(12):
        ns=[1+t//6+(t//3%2)*(u+1)+t%3*(l+2) for l in range(8)]
        pair=tuple(sum(P[n+(u+1)*(l+2)*zz]<<(4992*l) for l,n in enumerate(ns)) for zz in (0,1))
        vals.append(pair)
    return vals
def panel(x,b,u):
    k=(np.where(x==r,1,4) if u==0 else (4 if u==1 else 2))*4
    px=[]
    for l in range(8):
        n=1+((r>=2)==b)+(s//28==r)*(u+1)+((s//7%4==c).astype(int)+(s%7==d))*(l+2)
        A=N[n];B=N[n+(u+1)*(l+2)]
        y=(A*np.asarray(k).reshape(1,-1,1)).sum(axis=1)+((B-A)*np.asarray(k).reshape(1,-1,1)).max(axis=1)
        px.append(y.max(axis=0))
    return sum(int(v)<<(128*i) for i,v in enumerate(np.array(px).ravel()))
def header():
    return '''import Panel26
namespace Panel26
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000
set_option Elab.async false
'''
if __name__ == "__main__":
    for u in range(12):
        code=header()
        code+=f'def T{u} (t : Nat) : Nat × Nat :=\n'
        for j,(o,a) in enumerate(book(u)):
            code+=f'  if t == {j} then ({hex(o)}, {hex(a)}) else\n'
        code+='  (0,0)\n'
        code+=f'theorem table{u} : tableCheck {u} T{u} = true := by decide +kernel\n'
        (out/f'Table26x{u}.lean').write_text(code+'end Panel26\n')
        for x in range(5 if u==0 else 1):
          for b in range(2):
            tag=f'X{x}B{b}U{u}'
            code=header().replace('import Panel26',f'import Table26x{u}')
            code+=f'def D{tag} : Nat := {hex(panel(x,b,u))}\n'
            code+=f'theorem chk{tag} : panel {x} {b} {u} T{u} D{tag} = true := by decide +kernel\n'
            (out/f'Test26{tag}.lean').write_text(code+'end Panel26\n')
