"""Generate only proposed ceilings. Local25.lean recomputes all cell costs."""
from pathlib import Path
import numpy as np,sys
d=dict(np.load(sys.argv[1]))
out=Path(sys.argv[2])
assert (d['keys'][:39,0]==0).all() and np.array_equal(d['keys'][:39,1],np.arange(39))
assert not d['flags'][:39,0].any()
def word(u,b):
    vals=d['corners'][:39,b,0] if u==0 else d['columns'][:39,b,0,u-1]
    k=20*(6 if u==0 else 18 if u==1 else 3**(u+1))
    return hex(sum(int(y)*k<<(128*i) for i,y in enumerate(vals)))
for b in range(2):
    for u in range(12):
        name=f'L{b}x{u:02}'
        code=f"""import Local25
open Local25 OddCoverShape
namespace Local25
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option Elab.async false
def cap{name} : Nat := {word(u,b)}
theorem proof{name} : scan 0 (decodeV16 0) {b} {u} 0 cap{name} = true := by decide +kernel
end Local25
"""
        (out/f'Scan{name}.lean').write_text(code)
links=['import LocalLink25','namespace Local25','set_option maxHeartbeats 50000000',
       'set_option maxRecDepth 30000','set_option Elab.async false']
final=['import LocalLinks25']
for b in range(2):
    for u in range(12):
        name=f'L{b}x{u:02}'
        links.append(f'theorem link{name} : links {b} {u} {word(u,b)} = true := by decide +kernel')
        final.append('import Scan'+name)
links.append('end Local25')
(out/'LocalLinks25.lean').write_text('\n'.join(links)+'\n')
final.extend(['namespace Local25','set_option maxHeartbeats 6000000','set_option maxRecDepth 40000',
              'set_option Elab.async false','theorem window (b : Fin 2) (u : Nat) (hu : u < 12) : PaidAt b u := by',
              '  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;>',
              '    rcases (show '+' ∨ '.join(f'u={j}' for j in range(12))+' by omega) with '+'|'.join(['rfl']*12)])
for b in range(2):
    for u in range(12):
        name=f'L{b}x{u:02}'
        final.append(f'  · exact bridge proof{name} link{name}')
final.extend(['end Local25','#print axioms Local25.window'])
(out/'LocalWindow25.lean').write_text('\n'.join(final)+'\n')
