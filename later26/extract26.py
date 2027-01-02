"""Read unchanged price, shape and weight definitions from the project."""
from pathlib import Path
import re,sys
src=Path(sys.argv[1])
dst=Path(sys.argv[2])
def read(name):return (src/(name+'.lean')).read_text()
def defs(name,keys):
    x=read(name)
    for key in keys.split():
        q=re.search(r'^(?:def|structure|abbrev) '+re.escape(key)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',x,re.M|re.S)
        if not q:raise ValueError((name,key))
        yield q[0].strip() + ('\n]' if key.startswith('part') and q[0].strip()[-1]!=']' else '')
out=['import BankData21','import Totals25','import Mathlib.Data.Fin.VecNotation',
     'namespace OddCoverTail26','set_option Elab.async false','open OddCoverTotals25',
     'namespace OddCoverSlots','abbrev Residual := Bool × Fin 6','end OddCoverSlots',
     *defs('FirstRates16','firstRate'),*defs('Book16','lightBook residualBook'),
     *defs('Offset16','numerator denominator'),'namespace OddCoverReserve',
     *defs('Reserve13','Entry large size hole cell Entry.w Entry.weight')]
for m in [f'Ordinary{i}' for i in range(5)]+['Projection','Terminal']:
    name=m+'Reserve13'
    parts=re.findall(r'^def (part\d+) : List Entry',read(name),re.M)
    out+=['namespace '+name,*defs(name,' '.join(parts+['entries'])),'end '+name]
out+=['end OddCoverReserve',*defs('MiddleFunds17','midEntry'),
      'def up (n d : ℕ) := (n+d-1)/d',*defs('Edge16','edgeNum edgeDen tailBill'),
      'end OddCoverTail26']
(dst/'TailInputs26.lean').write_text('\n\n'.join(out)+'\n')
