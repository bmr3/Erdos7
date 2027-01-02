"""Generate upper certificates, lower witnesses and aligned job lists.

The first pass ranks fixed candidates in the same order as few26, so
the first 100 can be imported directly. The second pass scores vertical
rows, then tries the eight heights on the four best rows. Numerical
scores only select tests. The Lean definitions check all proposed data.
"""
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


# Fixed horizontal marks across all positive u and all tariffs.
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

choices=list(f.most_common())
choices=choices[:1600]
# Keep the lists short for the kernel and the random-access lookup.
for i in range(1,16):
    data=[]
    for (g,p,k),count in choices[i*100:i*100+100]:
        vals=raw(g,p,k)
        cap=sum(2**60<<(128*h)for h in range(39))+sum(int(x)<<(128*(39+h)) for h,x in enumerate(vals.ravel()))
        data.append(f'({g},{p},{k},{hex(cap)})')
    s=f'''import One26
namespace Masked26
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false
def fixed{i:02} : List Case := [
'''+',\n'.join(data)+f''']
theorem good{i:02} : fixed{i:02}.all accepted = true := by decide +kernel
end Masked26
'''
    (outdir/f'Fixed27x{i:02}.lean').write_text(s)
print('Additional fixed candidates',len(choices)-100)
intro='''namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverInteger
open Masked26 CommonCorner26
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 85000
set_option Elab.async false
'''
body='import Projected27\n'+''.join(f'import Fixed27x{i:02}\n'for i in range(1,16))+intro+'''
def pool : Cases := [additions,'''+','.join(f'fixed{i:02}' for i in range(1,16))+''']

lemma cons_ok {row : List Masked26.Case} {rest : Cases}
    (h : row.all accepted = true) (hs : Sound rest) : Sound (row::rest) := by
  intro xs hx
  rcases List.mem_cons.mp hx with rfl|hc
  · exact h
  · exact hs _ hc

theorem sound_pool : Sound pool := by
  unfold pool
  apply cons_ok accepted_all
'''+''.join(f'  apply cons_ok good{i:02}\n'for i in range(1,16))+'''  simp [Sound]
end
end Common27
#print axioms Common27.sound_pool
'''
(outdir/'Pool27.lean').write_text(body)
where={z:i for i,(z,v) in enumerate(choices)}
indexBy={(int(g),int(l),int(p)):i for i,(g,l,p,q,h,t)in enumerate(cfg['selected'])}
table=[[] for _ in indexBy]
pruned=set()
for g,l,p,k,h,ds in res:
    if (g,p%28,k) not in where:continue
    j=indexBy[g,l,p]
    table[j].append((k,where[g,p%28,k]))
    pruned.add((g,l,p,k))
reduced=[(g,l,p,k,h,y,x) for g,l,p,k,h,y,x in jobs if (g,l,p,k) not in pruned]
SIZE=len(reduced)
print('Remaining after the column test',len(reduced))
counts=Counter(indexBy[g,l,p]//120 for g,l,p,k,*_ in reduced)
public=[[]for _ in indexBy]
for g,l,p,k,*_ in reduced: public[indexBy[g,l,p]].append(k)
# Candidate numerators for the vertical edge.
def gen(g):
 b,row,col=[(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)][g//560]
 r,c=np.array([(i,j) for i in range(5) for j in range(4) if (int(i>=2),j)!=(b,0) and (i,j)!=(row,col)]).T
 z=(r>=2).astype(int)
 d=z*4+c;d=np.where(d<4*b,d,d-1)
 q=g//2%280
 score=((q//140==z).astype(int)+(q//28%5==r)+(q//7%4==c)+(q%7==d))
 m=154-np.maximum(0,42*score*(g%2)-49)
 return r,c,z,d,m

def val(g,b,x,v):
 r,c,z,d,m=gen(g)
 S=np.arange(140)[:,None]
 w=4*np.where(x==r,1,4)
 j=1+(b==z)+(S//7%4==c)*(v+1)+(S%7==d)*(v+1)+(S//28==r)
 a=P[m,j]
 diff=P[m,j+(v+1)]-a
 W=w.reshape(1,-1,1)
 return (a*W).sum(1)[:,None,:]+diff*W

def pack(a):
 assert a.min()>=0 and a.max()<2**60
 return hex(sum(int(x)<<(128*i)for i,x in enumerate(a.ravel())))
def batch(L):
 return '['+',\n'.join(pack(x)for x in L)+']'

def group_eval(key,targets,allv=False):
 g,x,rr=key
 b,r=divmod(rr,5)
 mats=np.stack([val(g,b,x,v)for v in range(1,9 if allv else 2)])
 n=mats.shape[0]
 nu=np.arange(1,n+1)[:,None]
 d=6*5**(nu+1)*(nu+1)**2
 lane=np.array([l for l,p,k,h in targets])
 idx=np.array([k%28 for l,p,k,h in targets])
 due=np.array([h for l,p,k,h in targets])
 A=mats[:,28*r:28*r+28,:,:].max(2)
 M=A.reshape(n,4,7,39)
 C=M.max(2)
 B=M.max(1)
 U=A.max(1)
 upper=A[:,idx,lane]+nu*C[:,idx//7,lane]+nu*(B[:,idx%7,lane]+nu*U[:,lane])
 # For each possible (place,cell) lower witness, count the covered jobs.
 all_low=mats.reshape(n,-1,39)
 w=(nu+1)**2
 counts=0
 for i in range(n):
  counts+=np.maximum(0,w[i]*all_low[i][:,lane]-upper[i])//d[i]
 win=(counts>=due).sum(1)
 best=int(win.argmax())
 s,z=divmod(best,mats.shape[2])
 low=all_low[:,best,:]
 success=[(g,l,p,k)for (l,p,k,h),v in zip(targets,counts[best]) if v>=h]
 if not allv:return len(success)
 rows,cols,*_=gen(g)
 data=f'⟨{g},{x},{b},{r},{batch(A.transpose(1,0,2))},{batch(C.transpose(1,0,2))},{batch(B.transpose(1,0,2))},{pack(U)},decodeV16 {s},({rows[z]},{cols[z]}),{pack(low)}⟩'
 return data,success

already={(g,l,p,k)for g,l,p,k,*_ in res}
groups={}
for g,l,p,k,h,y,x in jobs:
 if (g,l,p,k)in already or x<h:continue
 if all(cfg['flags'][index[g,l],m]for m in range(p%28,140,28)):continue
 groups.setdefault((g,p//28,k//28),[]).append((l,p,k,h))
scores=Counter({key:group_eval(key,ts)for key,ts in groups.items()})
print('possible rows',len(groups),'one level',sum(scores.values()))
header="""namespace Vertical27
open OddCoverShape
set_option maxHeartbeats 110000000
set_option maxRecDepth 60000
set_option Elab.async false
"""
tc='import VerticalDef27\n'+header
for m in [35,77,119,154]:
 tc+=f'def PC{m} (t : Nat) : Nat × Nat :=\n'
 for t in range(12):
  A=np.stack([P[m,1+t//6+t//3%2+t%3*(v+1)]for v in range(1,9)])
  D=np.stack([P[m,1+t//6+t//3%2+(1+t%3)*(v+1)]for v in range(1,9)])
  tc+=f'  if t == {t} then ({pack(A)},{pack(D)}) else\n'
 tc+='  (0,0)\n'
tc+='def prices : Book := fun m => if m == 0 then fun _ => (0,0) else if m == 35 then PC35 else if m == 77 then PC77 else if m == 119 then PC119 else PC154\n'
tc+='theorem priceValid : correct prices = true := by decide +kernel\nend Vertical27\n'
(outdir/'VerticalBook27.lean').write_text(tc)
total=0
vs={}
for i,(key,n) in enumerate(scores.most_common(4)):
 data,hit=group_eval(key,groups[key],True)
 vs.update({j:i for j in hit})
 if i%4==0: text='import VerticalBook27\n'+header+f'def vertical{i//4:02} : List Test := [\n'
 else:text+=',\n'
 text+=data
 total+=len(hit)
 if i%4==3:
  text+=f']\ntheorem verified{i//4:02} : vertical{i//4:02}.all (good prices) = true := by decide +kernel\nend Vertical27\n'
  (outdir/f'VTest27x{i//4:02}.lean').write_text(text)
  print('through',i+1,'count',total)
names=sorted(set(vs.values()))
assert list(range(4))==names
add='''namespace Common27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverInteger
open Vertical27 CommonCorner26
noncomputable section
set_option maxHeartbeats 160000000
set_option maxRecDepth 85000
set_option Elab.async false
'''
s='import CreditList27\n'+''.join(f'import VTest27x{j:02}\n'for j in range(1))+add+'''
def rowTests : Banks := ['''+','.join(f'vertical{j:02}'for j in range(1))+''']

lemma cons_bank {xs : List Vertical27.Test} {ts : Banks}
    (h : xs.all (Vertical27.good prices) = true) (ht : CertifiedBanks ts) :
    CertifiedBanks (xs::ts) := by
  intro ys hy
  rcases List.mem_cons.mp hy with rfl|hh
  · exact h
  · exact ht _ hh

theorem certifiedRows : CertifiedBanks rowTests := by
  unfold rowTests
'''+''.join(f'  apply cons_bank Vertical27.verified{j:02}\n'for j in range(1))+'''  simp [CertifiedBanks]
end
end Common27
#print axioms Common27.certifiedRows
'''
(outdir/'RowTests27.lean').write_text(s)
# Each instruction is aligned with a published job. The tag 65535 keeps
# the job, and a mismatch in the proposed test keeps it as well.
indexBy={(int(g),int(l),int(p)):i for i,(g,l,p,q,h,t)in enumerate(cfg['selected'])}
ids=[[]for _ in range(24)]
for g,l,p,k,*_ in jobs:
 key=(g,l,p,k)
 if key in pruned:continue
 ids[indexBy[g,l,p]//120].append(vs.get(key,65535))
remaining=sum(cs.count(65535)for cs in ids)
assert remaining==SIZE-len(vs)
print('Observed remaining in Python',remaining)
s='import Pool27\nimport RowTests27\n'+add
for i in range(24):
    payload=',\n'.join(str(ds)for ds in table[120*i:120*i+120])
    s+=f'''
def extras{i:03} : List Helps := [{payload}]
def work{i:03} : Batch × List ℕ :=
  ((entriesJoint24x{i:03},routes{i:03},extras{i:03}),{ids[i]})
'''
s+='''
def plan : List (Batch × List ℕ) := ['''+','.join(f'work{i:03}'for i in range(24))+''']

theorem paired : plan.map (fun s => source s.1) = CommonData.zip routes := by rfl
end
end Common27
#print axioms Common27.paired
'''
(outdir/'Picks27.lean').write_text(s)
