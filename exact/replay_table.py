"""Export integer pairs for the 1,900 ordinary and the 89 terminal tables.
Each output row contains 140 upper costs and 140 lower reserves. When an
xi49 is fixed, the credit is applied before the cost is recorded.
"""
from reduce import *
import finish12 as F
def standard_table(line):
    q,c,j,v,w,expected=line
    g=Grid(c);condition(g,v)
    kk=(2,) if type(w[0]) is int else (1,2,3)
    a,b=tight(g,q,j,w,kk)
    assert int(ratio(a,b).max())==expected<S
    return (c,j,v),a,b
def dump(path,rows):
    with open(path,'w')as f:
        for key,a,b in rows:
            assert a.shape==b.shape==(140,) and 0<=a.min() and b.min()>0
            f.write(json.dumps([list(key),list(map(int,a)),list(map(int,b))],separators=(',',':'))+'\n')
if __name__=='__main__':
    jobs=int(sys.argv[1])
    f=json.loads(Path('finish.json').read_text())
    cert={(l,i):w for l,i,w in f['special']}
    leaves=np.loadtxt('leaves.csv',skiprows=1,delimiter=',',dtype=np.int64)
    assert leaves.shape==(868,8)
    states={}
    for h,l,i,d,v,a,b,m in leaves.tolist():
        key=(h,l,i if d else -1)
        states.setdefault(key,[]).append((i,v,a,b,m))
    assert len(states)==89
    tasks=[(h,None if l<0 else l,None if i<0 else i,cert.get((l,i), f['first'][h] if l<0 else f['second'][l]))for h,l,i in sorted(states)]
    def last(pool):
        for h,l,i,C,B in pool.imap(F.run_table,tasks,chunksize=1):
            key=h,-1 if l is None else l,-1 if i is None else i
            group=states[key]
            for k,v,a,b,m in group:
                A=C[:,k if C.shape[1]>1 else 0]
                assert (int(A[v]),int(B[v]),int(ratio(A,B).max()))==(a,b,m)
            A=C[:,[k for k,*_ in group]].max(1) if C.shape[1]>1 else C[:,0]
            assert int(ratio(A,B).max())<S
            yield key,A,B
    with Pool(jobs)as pool:
        dump('terminal.jsonl',last(pool));print('PASS final table',flush=True)
        lines=read(29)[0]
        assert len(lines)==1900
        dump('ordinary.jsonl',pool.imap(standard_table,lines,chunksize=1))
        print('PASS ordinary table',flush=True)
