"""Regenerate six central upper-bound certificates and their attaining labels.

Run from exact after compile.sh. Python and the C reference propose integer
data. The Lean code checks the data against the layer and grid definitions.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path

import numpy as np

from check_class17 import project, summary24
from peak17 import pack
from soporte import Grid, cases

if not __debug__:
    raise RuntimeError("Enable assertions")

HEADER = """import Cached18
namespace OddCoverAxes.Scan18
open OddCoverShape
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option Elab.async false
"""

def values(s):
    g=Grid(s)
    base = np.array([0,36032716])[:,None] * np.maximum(0,np.arange(200)-2)[None,:]
    _,_,two = g.run((np.stack([np.zeros_like(base),base],1),0),second=True)
    high=two.max(-1).reshape(5,28)
    b,r,c=cases[s]
    cells=','.join(f'({i},{j})' for _,i,j in g.g)
    return f"""def sharp{s} : Fields where
  b := {b}
  r := {r}
  c := {c}
  l := [{cells}]
  codeA := {pack(high)}
  codeB := 0
  codeC := 0
  tail := 0
"""


def reduced(g,si,s,t):
    i,r,c,k,h,m=summary24(g,si,s,t)
    b,d,hx,e = np.array(list(product(range(2),range(2),range(3),range(2)))).T
    ix=lambda b,d,h,e:12*b+6*d+2*h+e
    same=i[...,ix(b,b,hx,e)]-r[...,ix(b,b,hx,e)]
    opp=i[...,ix(b,1-b,hx,e)]-same
    match=np.where(b==e,k,same[...,ix(e,b,hx,e)])
    assert (match>=h).all()
    return i,r,c,k,h,m,match,same,opp,b,d,hx,e


def codes(s):
    g=Grid(s)
    zz=[]
    for x,y in product(range(3),range(2)):
        i,r,c,k,match0,m,match,same,opp,b,d,hx,e=reduced(g,s,x,y)
        T=np.concatenate((r[...,[0,6]],c[...,[0,2,4]],k[...,:2],m,opp[...,[0,2,4,12,14,16]],same[...,[0,2,4,12,14,16]],match0[...,[*range(6),*range(12,18)]]),-1)
        assert T.max()<1024
        zz.extend(int(z) for z in T.flat)
    assert len(zz)==203*32
    return f'def num{s} : ℕ := {hex(sum(n<<(10*i) for i,n in enumerate(zz)))}'


def build(si):
    g=Grid(si)
    bands = {(s,t):summary24(g,si,s,t) for s,t in product(range(3),range(2))}
    rate=36032716
    ref=np.zeros((4,5,28,24),dtype=np.int64)
    for u,v in product(range(12),range(9)):
        den=((6 if not u else 18 if u==1 else 3**(u+1))*(20 if not v else 5**(v+1))*(u+1)*(v+1)**2)
        i,r,c,k,h,m=bands[min(2,u),min(1,v)]
        score=i+u*r+v*c+np.maximum((v+1)*h,m+v*k)+((u+1)*(v+1))*m
        ref[2*(u>0)+(v>0)]+=(rate*project(score,u,v)+den-1)//den
    for j,(b,d,h,e) in enumerate(product(range(2),range(2),range(3),range(2))):
        F=ref[:,:,:,j]
        yield f'def q{si}x{j} : Fields := {{ sharp{si} with codeA := {pack(F[0])}, codeB := {pack(F[1,:,0])}, codeC := {pack(F[2,0,:])}, tail := {F[3,0,0]} }}\n'


def attain():
    L=[[23],[19,23],[5,23],[4,5,21,23],[4,5,23],[21,23]]
    text='import Winners18\n'+''.join(f'import Tight{c}18\n' for c in 'ABCDEF')
    text+="""
namespace OddCoverAxes.Scan18
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

"""
    for s,ww in enumerate(L):
        ids=','.join(f'q{s}x{j}' for j in ww)
        rc=' | '.join('rfl' for j in ww)
        text+=f"""theorem won{s} : Sharp sharp{s} := by
  apply sharp_of_won checked{s} [{ids}] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with {rc}
"""
        for j in ww:
            text+=f'  · exact ⟨({j//12},{j//6%2},{j//2%3},{j%2}),t{s}x{j}⟩\n'
        text+='\n'
    return text+'''end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.won5
'''

def emit(s):
    A=f'sharp{s}'
    N=f'num{s}'
    text=HEADER+values(s)+'\n'+codes(s)+'\n\n'
    for j,w in enumerate(build(s)):
        text+=w.splitlines()[0]+'\n'
        text+=f'theorem t{s}x{j} : agree {A} {N} ({j//12},{j//6%2},{j//2%3},{j%2}) q{s}x{j} = true := by decide +kernel\n\n'
    for i in range(5):
        text+=f'theorem row{s}x{i} : testRow {A} {N} {i} = true := by decide +kernel\n'
    for u in [1,2]:
        text+=f'theorem tail{s}x{u} : testTail {A} {N} {u} = true := by decide +kernel\n'
    proofs=iter(f'⟨q{s}x{j},t{s}x{j}⟩' for j in range(24))
    def nest(dims):
        if not dims:return next(proofs)
        return '⟨'+(',\n    ' if len(dims)>1 else ',').join(nest(dims[1:]) for _ in range(dims[0]))+'⟩'
    text+=f'''
theorem checked{s} : Valid {A} {N} := by
  refine ⟨by decide +kernel,by decide +kernel,all5.mpr ⟨row{s}x0,row{s}x1,row{s}x2,row{s}x3,row{s}x4⟩,
    tail{s}x1,tail{s}x2,?_⟩
  simp only [Prod.forall,Fin.forall_fin_two,all3]
  exact {nest([2,2,3,2])}

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.checked{s}
'''
    return text

def main():
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / "Lean"
    files = {f"Tight{letter}18.lean": emit(i) for i,letter in enumerate("ABCDEF")}
    files["Attain18.lean"] = attain()
    for name, text in files.items():
        if args.check:
            assert (root/name).read_text() == text, name
        else:
            (root/name).write_text(text)
    print("PASS 6 shapes, 1218 tiles, 144 classes, 840 vertex bounds")


if __name__ == "__main__":
    main()
