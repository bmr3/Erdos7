"""Extract the exact finite maximum and rounding definitions from the parent project."""
from pathlib import Path
import re,sys
root=Path(sys.argv[1])
print('''import EnvelopeDefs23

/-! Definitions for an isolated build.  Source bodies are unchanged. -/
open Finset OddCoverShape
open scoped Classical
noncomputable section
''')
def select(name,names):
    src=(root/(name+'.lean')).read_text()
    ns=re.search(r'^namespace (\w+)',src,re.M)[1]
    print("namespace",ns)
    for d in names.split():
        a=re.search(r'^(?:def|abbrev) '+re.escape(d)+r'(?=\s|$).*?(?=\n[^ \t\n]|\Z)',src,re.M|re.S)
        if not a: raise ValueError((name,d))
        print(a[0].rstrip(),'\n')
    print("end",ns)
select("Jensen15","allowedPlaces")
select("Inc16","restLoad")
select("Choices16","secondary refined joinN coarse")
select("Layer16","denX denY")
select("Weighted16","up coarseDen")
print("end")
