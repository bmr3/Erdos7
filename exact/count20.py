"""Cross-check the packed input sizes, representative counts and joint jobs."""
import re
from matrix20 import LEAN,prepare
from relax20 import reps20

if not __debug__:
    raise RuntimeError("Assertions required")


def words(name):
    return [(int(g),int(w,16)) for g,w in
            re.findall(r'\((\d+),(0x[\da-f]+)\)',(LEAN/(name+'.lean')).read_text())]


def width(w,x):
    return sum(((w >> (3*(5*x+j))) & 7) % 5 == j for j in range(5))


def main():
    table={}
    for b in (0,1):
        gs,_,_,_,t=prepare(b)
        for j,g in enumerate(gs):
            table[g]=list(map(int,t[j].reshape(28,28).sum(axis=1)))
    plans={}
    old=new=peaks=0
    for name,n in [('Plan18',27),('Restricted19',12)]:
        for g,w in words(name):
            assert plans.setdefault(g,w)==w
            r=reps20(g).astype(object)
            rows=set(r//28)
            old+=n*2*sum(width(w,x) for x in rows)*sum(table[g])
            new+=n*2*sum(width(w,p//28)*table[g][p%28] for p in set(r))
            peaks+=n*len(set(r))
    assert plans.keys()==table.keys()
    sizes=sum(width(w,x)<<(3*(5*g+x)) for g,w in plans.items() for x in range(5))
    encoded=re.search('sizes : ℕ := (0x[0-9a-f]+)',(LEAN/'Common20.lean').read_text())
    assert int(encoded[1],16)==sizes
    assert (old,new,peaks)==(19428234,16831074,441855)
    print('Joint jobs before column relabeling',old,'after',new,'maxima',peaks)
    selected=set()
    charges=[]
    for n,z in words('Selection20'):
        subtotal=0
        for _ in range(n):
            z,t=divmod(z,2**26)
            t,r=divmod(t,128)
            g,p=divmod(t,140)
            assert r<64 or 100<=r<112
            assert p==reps20(g)[p]
            selected.add((r,g,p))
            subtotal+=2*width(plans[g],p//28)*table[g][p%28]
        assert z==0
        charges.append(subtotal)
    assert (len(selected),sum(charges))==(2808,200262)
    print('Selected triples',len(selected),'joint comparisons',sum(charges),'by chunk',charges)


if __name__=='__main__':
    main()
