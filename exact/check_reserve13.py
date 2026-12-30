"""Independent scalar check of conditioned masses and of the base-2^80 identity.
Requires only Python 3. Run from exact/.
"""
from pathlib import Path
import csv, json
from reserve13 import inputs

def unit(a):
    return 1 << (80*a)
def ones(a,b):
    return (unit(a*b)-1)//(unit(a)-1)
def grid(c):
    # labels are given directly by (branch of 15, row of 45, column of 45)
    d, r, k = [(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)][c]
    sites=[(u,v) for u in range(5) for v in range(4)
           if (int(u>=2),v)!=(d,0) and (u,v)!=(r,k)]
    blocks=sorted(set((int(u>=2),v) for u,v in sites))
    assert len(blocks)==7
    return [(u,v,blocks.index((int(u>=2),v))) for u,v in sites]
def check():
    tables={}
    for name in ['ordinary','projection','terminal']:
        tables[name]=[json.loads(l)for l in Path(name+'.jsonl').read_text().splitlines()]
    with open("leaves.csv") as stream:
        leaves=[tuple(map(int,r))for r in list(csv.reader(stream))[1:]]
    assigned={tuple(k):j for j,(k,a,b)in enumerate(tables['terminal'])}
    def slot(h,l,i):
        if h<3:return h
        if h>3:return h+73
        high=[151,153,207,209,221,223,235,237,249,251,263,265,277,279] if l==1 else (
             [11,67,151,153,165,167,179,181,193,195,207,209,221,223,235,237,249,251,263,265,277,279] if l in [11,14] else [])
        base=l+3 if l<2 else l+17 if l<12 else l+39 if l<15 else 76
        return base+(1+high.index(i) if i in high else 0)
    for h,l,i,recompute,*other in leaves:
        assert slot(h,l,i)==assigned[h,l,i if recompute else -1]
    assert len(leaves)==868
    print('PASS terminal slot map over',len(leaves),'leaves')
    count=0
    for group,rows in inputs():
        src=tables[group.lower().rstrip('01234')]
        if group.startswith('Ordinary'):src=src[380*int(group[-1]):380*(int(group[-1])+1)]
        for ((c,j,v,h,l,i,w),(key,a,b))in zip(rows,src,strict=True):
            G=grid(c)
            W=[sum((w>>(30*s+10*m))%1024 for m in range(3)) for s in range(len(G))]
            assert max(W)<=1000 and w>>(30*len(G))==0
            p=105000 if h==17 else 65000 if l==17 else 41000
            hor=[6-2*(r==v//28)-2*(s==h)for s,(r,t,k) in enumerate(G)]
            ver=[20-4*(t==(v//7)%4)-4*(k==v%7)-4*(s==l)for s,(r,t,k) in enumerate(G)]
            xi=[sum((hor[s]-(r==x//28))*(ver[s]-(t==x//7%4)-(k==x%7))*W[s]
                    for s,(r,t,k) in enumerate(G))-p for x in range(140)]
            assert xi==b,(group,key)
            if group.startswith('Ordinary'):
                assert [c,j,v]==key
                poly=sum((hor[s]*ones(28,5)-unit(28*r))*
                         (ver[s]*ones(1,28)-ones(1,7)*unit(7*t)-ones(7,4)*unit(k))*W[s]
                         for s,(r,t,k)in enumerate(G))
                assert poly==sum((d+p)*unit(k)for k,d in enumerate(b))
            count+=1
        print('PASS',group,len(rows),'rows')
    print('PASS',count,'conditioned reserves x 140 =',140*count,'scalar comparisons')
    assert count==2007
if __name__=='__main__':check()
