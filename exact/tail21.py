"""Propose the six projections and rounded interior costs for 12 branch tables."""
from relax20 import Grid, np, packed, tree
import argparse
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
out=['import Init','namespace OddCoverTails21','set_option maxRecDepth 18000','set_option maxHeartbeats 7000000','set_option Elab.async false']
def lookup(items,g):
    out.extend(['def '+g+' (j : Nat) : Nat :=','  '+tree(sorted(items.items()),'j'),''])
for s in range(6):
 g=Grid(s)
 x=g.mark[1].sum(1).reshape(2,5,4,7)
 y=(g.mark[2]+g.mark[3]).sum(1).reshape(2,5,4,7)
 a=np.maximum(g.h-1,0).sum(1).reshape(2,5,4,7)
 def pr(z,k):return np.broadcast_to(z.max(tuple(1+i for i in range(3) if k>>i&1),keepdims=True),a.shape)
 images=[a+x+y,a+x+2*y,a+2*x+y,a+2*x+2*y,x,y]
 for b in range(2):
  f=2*s+b
  tab={6*k+j:packed(map(int,pr(z,k)[b].ravel())) for j,z in enumerate(images) for k in range(8)}
  lookup(tab,'geo'+str(f))
  data={}
  for u in range(1,12):
   for v in range(1,9):
    d=(u+1)*(v+1)**2*3**(u+1)*5**(v+1)
    z=np.zeros_like(x)
    for k in range(8):
     m=(u if k&1 else 1)*(v if k&2 else 1)*(v if k&4 else 1)
     z+=m*(pr(a+min(u,2)*x+min(v,2)*y,k)+max(0,u-2)*pr(x,k)+max(0,v-2)*pr(y,k)+(u+1)*(v+1))
    A=(z[b]*8*216196296+d-1)//d
    assert A.max()<2**(54-(d.bit_length()-1))
    data[(u-1)*8+v-1]=packed(map(int,A.ravel()))
  lookup(data,'fees'+str(f))
for n in ['geo','fees']:
 out+=['def '+n+' (s : Nat) : Nat → Nat :=']+['  if s = '+str(i)+' then '+n+str(i)+' else' for i in range(11)]+['  '+n+'11']
out+=['end OddCoverTails21','']
ap=argparse.ArgumentParser()
ap.add_argument('--dest',type=Path,default=Path(__file__).resolve().parent.parent/'Lean')
mode=ap.add_mutually_exclusive_group(required=True)
mode.add_argument('--write',action='store_true')
mode.add_argument('--check',action='store_true')
args=ap.parse_args()
path=args.dest/'TailData21.lean'
if args.write:path.write_text('\n'.join(out))
else:assert path.read_text()=='\n'.join(out)
print('PASS TailData21.lean')
