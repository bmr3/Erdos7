"""Rebuild ordinary entries and packed checks. Run from exact/."""
from reserve13 import inputs
from pathlib import Path
import sys
def render(prefix,entries):
    ns=prefix+'Reserve13'
    table=prefix+'Rows12'
    txt=f'''import Packed13
import {table}

namespace OddCoverReserve.{ns}
open OddCoverWords
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000

'''
    tags=[]
    term=''
    for i in range(0,len(entries),40):
        a=i//40
        tags.append('part'+str(a))
        term=f'check{a}'if a==0 else f'(batch_append {term} check{a})'
        txt+=f'def part{a} : List Entry := [\n'
        txt+=',\n'.join('  ⟨%d,%d,%d,%d,%d,%d,0x%x⟩'%v for v in entries[i:i+40])
        txt+='\n]\n\n'
        txt+=f'theorem check{a} : batch part{a} {table}.part{a} = true := by decide +kernel\n\n'
    txt+=f'''def entries := {' ++ '.join(tags)}

theorem correct : batch entries {table}.data = true :=
  {term}

end OddCoverReserve.{ns}
#print axioms OddCoverReserve.{ns}.correct
'''
    return ns+'.lean',txt
if __name__=='__main__':
    for prefix,rows in inputs():
        if not prefix.startswith('Ordinary'): continue
        name,body=render(prefix,rows)
        p=Path('../Lean')/name
        if '--check' in sys.argv:assert p.read_text()==body
        else:p.write_text(body)
        print(name,len(rows),len(rows)*140)
