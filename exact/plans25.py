"""Produce an isolated, verbatim copy of the two plan lists for the kernel checks."""
import sys,re
from pathlib import Path
src,dest=map(Path,sys.argv[1:])
out='import EnvelopeDefs23\nnamespace OddCoverRows18\n'
keys=[]
for path,name,n in [('Plan18','maps18',207),('Restricted19','plain19',6)]:
    text=(src/(path+'.lean')).read_text()
    z=text.index('def '+name+' : List')
    block=text[z:text.index(']',z)+1]
    out+=block+'\n'
    vs=re.findall(r'\((\d+),0x',block)
    assert len(vs)==len(set(vs))==n
    keys+=list(map(int,vs))
assert len(set(keys))==209
out+='end OddCoverRows18\nnamespace OddCoverReplay25\ndef groups : List Nat := '+str(sorted(set(keys)))+'\nend OddCoverReplay25\n'
(dest/'PlanLists25.lean').write_text(out)
