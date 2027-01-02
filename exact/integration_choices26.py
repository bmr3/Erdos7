"""Build untrusted suggestions for the selection checker from the original stream."""
from pathlib import Path
import sys,ast,re,numpy as np
L,table,out=map(Path,sys.argv[1:])
d=dict(np.load(table))
C={}
for k,(n,x) in enumerate(re.findall(r'\((\d+),(0x[0-9a-f]+)\)',(L/'Selection20.lean').read_text())):
 x=int(x,16)
 for m in range(int(n)):
  w=(x>>(26*m))%(1<<26)
  t=w%128
  h=(1<<(t//8))|(1<<(t%8)) if t<100 else t+28
  C[w//128//140,w//128%140,h]=(k,m)
assert len(C)==2808
for f in range(5):
 src=(L/f'RouteBlock{f}.lean').read_text()
 def subst(m):
  results=[]
  for rs in ast.literal_eval(m[1]):
   ys=[]
   for j,i in rs:
    g,_,p,_,_,t=d['selected'][i]
    ys.append((j,*C[g,p,t]))
   results.append(ys)
  return 'List (List Move) := '+str(results)
 src=re.sub(r'List \(List Route\) := (.*)',subst,src)
 src=src.replace('import Routes24','import Complete24\nimport Select26').replace('namespace OddCoverReplay24','namespace OddCoverBridge26\nopen OddCoverReplay24 OddCoverReplay25').replace('end OddCoverReplay24','end OddCoverBridge26').replace('RoutedBlock','SelectedBlock').replace('link_sound','selected_sound').replace('link','prove')
 (out/f'Stream26x{f}.lean').write_text(src)
src=(L/'AllVertices24.lean').read_text().split('/--')[0].replace('namespace OddCoverReplay24','namespace OddCoverBridge26\nopen OddCoverReplay24').replace('RouteBlock','Stream26x').replace('RoutedBlock','SelectedBlock').replace('addRouted','addSelected').replace(' link',' prove').replace('fullLinks','allSelected')
(out/'AllSelected26.lean').write_text(src+'end OddCoverBridge26\n#print axioms OddCoverBridge26.allSelected\n')
