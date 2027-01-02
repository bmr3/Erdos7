"""Rank useful fixed-mark improvements. The kernel independently verifies
each candidate, its contribution to each bill, and the residual count."""
from pathlib import Path
import re,sys
from functools import cache
C,src,outdir=map(Path,sys.argv[1:])
import numpy as np
from collections import Counter
cfg=dict(np.load(C/'columns.npz'));d=dict(np.load(C/'common24.npz'))
index={(int(g),int(l)):n for n,(g,l,t) in enumerate(cfg['keys'])}
parts={(int(g),int(r),int(p)):z.astype(int) for g,r,p,z in zip(d['g'],d['r'],d['p'],d['parts'])}
jobs=[]
for g,l,p,q,limit,t in cfg['selected']:
    g,l,p,q,limit,t=map(int,[g,l,p,q,limit,t])
    n=index[g,l]
    a=cfg['columns'][n,:,p%28,:].astype(int).sum(1)
    b=cfg['pre'][n,:,p//28].astype(int)
    z=parts[g,l,p]
    h=z[:,0]+np.repeat(a+b,140)-limit
    bad=np.flatnonzero(h>0).tolist()
    for k in bad:
        jobs.append((g,l,p,k,h[k],a[k//140]-z[k,2],b[k//140]-z[k,1]-z[k,3]))
lean=(src/'PriceData21.lean').read_text()
P=np.zeros((155,141,39),dtype=np.int64)
for m in [35,77,119,154]:
 w=[int(w,16) for w in re.findall('0x[0-9a-fA-F]+',lean.split(f'private def quoted{m}')[1].split('private def')[0].split('def price')[0])]
 P[m,:,:]=np.array([[(x>>(128*i))%(1<<128) for i in range(39)] for x in w],dtype=np.int64)
u=np.arange(1,12);den=np.where(u==1,360,20*3**(u+1))
def raw(g,p,k):
 b,row,col=[(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)][g//560]
 r,c=np.array([(i,j) for i in range(5) for j in range(4) if (int(i>=2),j)!=(b,0) and (i,j)!=(row,col)]).T
 z=(r>=2).astype(int)
 d=z*4+c;d=np.where(d<4*b,d,d-1)
 q=g//2%280
 score=((q//140==z).astype(int)+(q//28%5==r)+(q//7%4==c)+(q%7==d))
 m=154-np.maximum(0,42*score*(g%2)-49)
 x=16-5*(p//7%4==c)-5*(p%7==d)
 j=1+(k//140==z)+(k//7%4==c)+(k%7==d)+(k//28%5==r)*(u+1)[:,None]
 a=P[m,j]*x[None,:,None]
 diff=P[m,j+(u+1)[:,None]]*x[None,:,None]-a
 val=(a.sum(1)+np.maximum(diff.max(1),0))*np.where(u==1,4,2)[:,None]
 return val
raw=cache(raw)
res=[]
for g,l,p,k,h,dy,dx in jobs:
 if h>dy:continue
 n=index[g,l]
 if all(cfg['flags'][n,m] for m in range(p%28,140,28)):continue
 vals=raw(g,p%28,k)[:,l]
 orig=cfg['columns'][n,k//140,p%28,:].astype(int)
 dec=orig-(vals+u*orig*den+(u+1)*den-1)//((u+1)*den)
 assert dec.min()>=0, (g,p,k,l,dec)
 if dec.sum()>=h:res.append((g,l,p,k,h,dec))
f=Counter((g,p%28,k)for g,l,p,k,h,d in res)
def emit(n):
  out='''import ShadowBook26
namespace Masked26
open OddCoverShape
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000
set_option Elab.async false
abbrev Case := Nat × Nat × Nat × Nat
def accepted (z : Case) : Bool :=
  let g := z.1
  let p := decodeV16 z.2.1
  let q := decodeQ16 z.2.2.1
  valid g && EdgeWide26.checkBill ((Local25.cells25 g).map (item g p q.1 BK q.2)) z.2.2.2
def additions : List Case := [
'''
  data=[]
  for (g,p,k),count in f.most_common(n):
    vals=raw(g,p,k)
    cap=sum((2**60)<<(128*i)for i in range(39))+sum(int(x)<<(128*(39+i)) for i,x in enumerate(vals.ravel()))
    data.append(f'({g},{p},{k},{hex(cap)})')
  out+=',\n'.join(data)+']\n'
  out+='theorem accepted_all : additions.all accepted = true := by decide +kernel\nend Masked26\n'
  (outdir/'One26.lean').write_text(out)
emit(100)
def selector(n):
  names={}
  for i,((g,p,k),w) in enumerate(f.most_common(n)):
    names.setdefault(g,[]).append((p,k,i))
  out='''import One26
import Single26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset Masked26
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 80000
set_option Elab.async false
def quickChoice (g p k : Nat) : Option Nat :=
'''
  for g,xs in names.items():
    out+=f'  if g == {g} then\n'
    for p,k,i in xs:
        out+=f'    if p % 28 == {p} && k == {k} then some {i} else\n'
    out+='    none\n  else\n'
  out+='  none\nend\nend CommonCorner26\n'
  (outdir/'Choice26.lean').write_text(out)
selector(100)
