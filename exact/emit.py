"""Export rows of integer certificates. No theorem about their mathematical
validity is generated here. Lean recalculates every strict comparison."""
from pathlib import Path
import json,sys
def load(name):
    return list(map(json.loads,Path(name+'.jsonl').read_text().splitlines()))
def packed(a,b):
    assert len(a)==len(b)==140
    z=0
    for x,y in reversed(list(zip(a,b))):
        assert type(x)==type(y)==int and 0<=x<2**48 and 0<y<2**32
        z=z*2**80+y*2**48+x
    for i in range(140):
        assert (z>>(80*i))%2**48==a[i] and (z>>(80*i+48))%2**32==b[i]
    return hex(z)
def render(name,rows):
    assert len({tuple(k) for k,a,b in rows})==len(rows)
    ns=name.title()+'Rows12'
    parts=[]
    src=['import Word12','namespace OddCoverWords.'+ns,'set_option maxHeartbeats 10000000']
    for i in range(0,len(rows),40):
        block='part'+str(i//40)
        parts.append(block)
        src.append('def '+block+' : List Nat := [')
        src.append(',\n'.join('  /- '+str(k)+' -/ '+packed(a,b)for k,a,b in rows[i:i+40]))
        src.append(']')
        src.append('theorem '+block+'_pass : '+block+'.all (check 140) = true := by decide +kernel')
    src.append('def data := '+' ++ '.join(parts))
    src.append('theorem valid : data.all (check 140) = true := by')
    src.append('  simp only [data, List.all_append, '+', '.join(p+'_pass'for p in parts)+', Bool.and_self]')
    src.append('theorem size : data.length = '+str(len(rows))+' := by decide +kernel')
    src.append('end OddCoverWords.'+ns)
    src.append('#print axioms OddCoverWords.'+ns+'.valid')
    return ns+'.lean','\n'.join(src)+'\n'
def emit(name,rows):
    n,txt=render(name,rows)
    p=Path('../Lean')/n
    if '--check' in sys.argv:assert p.read_text()==txt,n
    else:p.write_text(txt)
    print(n,len(rows),140*len(rows))
if __name__=='__main__':
    names=[a for a in sys.argv[1:] if not a.startswith('-')] or ['early','projection','terminal','ordinary']
    for name in names:
        rows=load(name)
        if name=='ordinary':
            assert len(rows)==1900
            for i in range(5):emit('ordinary'+str(i),rows[380*i:380*(i+1)])
        else:emit(name,rows)
