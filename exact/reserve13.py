"""Regenerate entries (shape, xi7, first, h, l, extra, weights) in table order.
Call in exact/ after regenerating all JSONL files. No native math package needed.
"""
from pathlib import Path
import json, sys
if not __debug__:raise RuntimeError("Python assertions required")

def packed(w):
    if type(w[0]) is int:w=[[0]*len(w),w,[0]*len(w)]
    assert len(w)==3 and all(len(v)==len(w[0]) for v in w)
    assert all(type(wt)==int and 0<=wt<=1000 for v in w for wt in v)
    return sum(w[m][s]<<(30*s+10*m)for m in range(3)for s in range(len(w[0])))
def inputs():
    f=json.loads(Path('finish.json').read_text())
    alt={(l,i):w for l,i,w in f["special"]}
    terminal=[]
    for row in Path('terminal.jsonl').read_text().splitlines():
        (h,l,i),_,_=json.loads(row)
        w=f['first'][h] if l<0 else alt.get((l,i),f['second'][l])
        assert len(w[0])==16
        terminal.append((2,207,47,h,17 if l<0 else l,280 if i<0 else i,packed(w)))
    assert len(terminal)==89
    yield 'Terminal',terminal
    opt={(c,j,v,k):(i,w) for q,c,j,v,opts,m in json.loads(Path('extra29.json').read_text())for k,(i,w) in enumerate(opts)}
    proj=[]
    for row in Path('projection.jsonl').read_text().splitlines():
        (c,j,v,k),_,_=json.loads(row)
        i,w=opt[c,j,v,k]; assert len(w[0])==16 and c==2
        proj.append((c,j,v,17,17,280 if i is None else i,packed(w)))
    assert len(proj)==18
    yield 'Projection',proj
    ordinary=[]
    for x,r in zip(Path('weights29.jsonl').read_text().splitlines(),Path('ordinary.jsonl').read_text().splitlines(),strict=True):
        q,c,j,v,w,m=json.loads(x)
        assert q==29 and [c,j,v]==json.loads(r)[0]
        ordinary.append((c,j,v,17,17,280,packed(w)))
    assert len(ordinary)==1900
    for u in range(5):yield 'Ordinary'+str(u),ordinary[380*u:380*(u+1)]
def render(prefix,entries):
    ns=prefix+'Reserve13'
    table=prefix+'Rows12'
    txt=f'''import Reserve13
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
        term=f'check{a}'if a==0 else f'(verify_append {term} check{a})'
        txt+=f'def part{a} : List Entry := [\n'
        txt+=',\n'.join('  ⟨%d,%d,%d,%d,%d,%d,0x%x⟩'%v for v in entries[i:i+40])
        txt+='\n]\n\n'
        if prefix == 'Terminal': continue
        expr=''
        step=3
        for j in range(0,len(entries[i:i+40]),step):
            chunk=f'g{a}_{j}'
            expr=chunk if j==0 else f'(verify_append {expr} {chunk})'
            txt+=f'theorem {chunk} : verify ((part{a}.drop {j}).take {step}) (({table}.part{a}.drop {j}).take {step}) = true := by decide +kernel\n'
        txt+=f'\ntheorem check{a} : verify part{a} {table}.part{a} = true := {expr}\n\n'
    txt+=f'''def entries := {' ++ '.join(tags)}

theorem correct : verify entries {table}.data = true :=
  {term}

end OddCoverReserve.{ns}
#print axioms OddCoverReserve.{ns}.correct
'''
    if prefix == 'Terminal':
        txt=txt.replace('import Reserve13','import TerminalFast17').replace(
            '  '+term+'\n','  verify_of_marked (by decide +kernel)\n')
    return ns+'.lean',txt
if __name__=='__main__':
    for prefix,rows in inputs():
        if prefix.startswith('Ordinary'): continue
        name,body=render(prefix,rows)
        p=Path('../Lean')/name
        if '--check' in sys.argv:assert p.read_text()==body
        else:p.write_text(body)
        print(name,len(rows),len(rows)*140)
