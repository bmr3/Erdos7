"""Emit batches of proofs. Each group is read as literal data by Read27."""
import sys
from pathlib import Path
import numpy as np
g=sorted(set(map(int,np.load(Path(sys.argv[1])/'certificates/columns.npz')['keys'][:,0]))-{0})
assert len(g)==208
out=Path(sys.argv[2])
head='''namespace Exact27
open OddCoverReplay24 OddCoverReplay25
set_option maxHeartbeats 500000000
set_option maxRecDepth 60000
set_option Elab.async false
'''
batches=[g[k:k+8] for k in range(0,208,8)]
for j,gs in enumerate(batches):
    mark=f'{j:02d}'
    t='import Batch27\n'+head
    t+=f'def pack{mark} : List (Nat × Caps) := [\n'+',\n'.join(f'  ({n},caps27 "g{n}.bin")' for n in gs)+']\n'
    t+=f'''theorem geo{mark} : pack{mark}.all (fun z => check book z.1 z.2) = true := by native_decide
#print axioms geo{mark}
end Exact27
'''
    (out/f'Bounds27x{mark}.lean').write_text(t)
for k,ns in enumerate([range(0,6),range(6,12),range(12,19),range(19,26)]):
    imports=''.join(f'import Bounds27x{j:02d}\n' for j in ns)
    t=imports+'import Links27\n'+head
    t+=f'def packs{k} := ['+', '.join(f'pack{j:02d}' for j in ns)+']\n'
    t+=f'''theorem reads{k} : packs{k}.all (fun ps => ps.all packedLink) = true := by native_decide
theorem checks{k} : packs{k}.all (fun ps => ps.all (fun z => check book z.1 z.2)) = true := by
  simp only [packs{k},List.all_cons,List.all_nil,'''+','.join(f'geo{j:02d}' for j in ns)+''',Bool.and_self]
'''+f'''#print axioms reads{k}
#print axioms checks{k}
end Exact27
'''
    (out/f'Reads27x{k}.lean').write_text(t)
