"""Split the last normalized case. Every value of h,l,xi49 is tested.
Test weights and the chosen extra discounts may depend only on already fixed marks.
The 140 residual vertices always use the same vector of weights.
"""
from clipped import *
from reduce import checkw

def run_table(t):
    h,l,i,w=t
    g=Grid(2); condition(g,47)
    checkw(g,w)
    g.x[:,h]+=2
    g.mixed=65
    if l is not None:
        g.y[:,l]+=4
        g.mixed-=24
    assert g.n==16 and np.all((g.x>=0)&(g.x<=5)) and np.all((g.y>=0)&(g.y<=14))
    assert ((g.x.max(0)<=4)|(g.x.min(0)>=4)).all()
    g.mass=((6-g.x[:,None,:])*(20-g.y)).reshape(140,g.n)
    sp=l in (1,11,14)
    if sp:
        a,b,c=tight(g,29,207,w,(1,2,3),special=2,extra=i)
        if i is None:
            cost=a[:,None]-c[7]
        else:
            cost=(a-c[7][:,i])[:,None]
    else:
        assert i is None
        a,b=tight(g,29,207,w,(1,2,3))
        cost=a[:,None]
    assert cost.shape[0]==140 and b.shape==(140,)
    return h,l,i,cost,b

def run(t):
    h,l,i,cost,b=run_table(t)
    val=ratio(cost,b[:,None])
    vmax=val.max(0)
    who=val.argmax(0)
    detail=np.column_stack((who,cost[who,np.arange(cost.shape[1])],b[who],vmax))
    print('test',h,l,i,int(vmax.max()),'failed',int((vmax>=S).sum()),flush=True)
    return h,l,i,detail

def main(jobs):
    f=json.loads(Path('finish.json').read_text())
    assert len(f['first'])==len(f['second'])==16 and f['first'][3] is None
    tasks=[(h,None,None,w) for h,w in enumerate(f['first']) if h!=3]
    tasks.extend((3,l,None,w) for l,w in enumerate(f['second']))
    records=[]
    with Pool(jobs) as pool:
        for h,l,i,a in pool.imap_unordered(run,tasks,chunksize=1):
            for k,row in enumerate(a.tolist()):
                records.append([h,-1 if l is None else l,-1 if len(a)==1 else k,0,*row])
        cert={(l,i):w for l,i,w in json.loads(Path('finish.json').read_text())['special']}
        retry=[(h,l,i,cert.get((l,i),f['second'][l])) for h,l,i,m,*r in records if r[-1]>=S]
        assert all(h==3 and l in (1,11,14) and 0<=i<280 for h,l,i,_ in retry), [(h,l,i) for h,l,i,w in retry]
        print('discounts',len(retry),flush=True)
        updates={(h,l,i):a[0].tolist() for h,l,i,a in pool.imap_unordered(run,retry,chunksize=1)}
    for r in records:
        key=tuple(r[:3])
        if key in updates:r[3:]=[1]+updates[key]
    records.sort()
    assert len(records)==868
    out='h135,l225,xi49,discount,vertex,cost,reserve,ceil_ratio\n'
    Path('leaves.csv').write_text(out+''.join(','.join(map(str,r))+'\n' for r in records))
    fail=[r for r in records if r[-1]>=S]
    print('unresolved',fail,flush=True)
    assert not fail
    print('PASS',len(records),'families, peak',max(records,key=lambda r:r[-1]),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
