"""External audit of Separate and Common against the actual rev21 ledger.

Run after exact/compile.sh. Instrument relax20.cpp to expose the individual
branch and coupled scores. Check both choices of reduced marks against
unrestricted maxima *before* rounding at each layer. Read the actual bank,
selection and interior words from the Lean source, without regenerating
budgets from the answers. This audit runs outside Lean.
"""
import os, ctypes as ct, re, subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
if not __debug__:
    raise RuntimeError("Assertions required")
import numpy as np
import relax20, matrix20, scan_free21
from ledger21 import tags, paired, lookup
from relax20 import P0, Grid, fixed, TAGS, tag, reps20, signature
from count20 import words, LEAN


def data():
    plan=dict(words('Plan18'))
    restricted=dict(words('Restricted19'))
    assert len(plan)==207 and set(restricted)==set(range(0,3360,560))
    assert all(plan.get(g,w)==w for g,w in restricted.items())
    keys=[(r,g) for r in range(2,41) for g in (restricted if fixed[r] else plan)]
    # Match every split and leaf of every pair tree, plus each dispatch.
    bank=(LEAN/'BankData21.lean').read_text()
    amounts={}
    expected=', '.join(f'({tag},{str(bool(fixed[r])).lower()})' for r,tag in enumerate(tags,2))
    assert '  ['+expected+']' in bank
    assert bank.count('if t = ')==39
    for j,(rs,items) in enumerate(paired(dict.fromkeys(keys,0))):
        s=bank.split(f'def pair{j} ',1)[1].split('def ',1)[0]
        values=[int(x,16) for x in re.findall('0x[0-9a-f]+',s)]
        assert len(values)==len(items)
        table=list(zip([x[0] for x in items],values))
        assert '\n'.join(lookup(f'pair{j}',table)) in bank
        for m,r in enumerate(rs):
            t=f'(pair{j} g >>> 32)' if m else f'pair{j} g'
            assert f'  if t = {tags[r-2]} then {t} else' in bank
            for g,w in table:
                amounts[r,g]=np.array([(w>>(64*i+32*m))&0xffffffff for i in range(140)])
    assert sorted(amounts)==sorted(keys)
    selection={tag(*p):j for j,p in enumerate(TAGS,2)} | {i+100:i+29 for i in range(12)}
    coupled=set()
    for n,w in words('Selection20'):
        for _ in range(n):
            w,k=divmod(w,1<<26)
            z,t=divmod(k,128)
            g,p=divmod(z,140)
            r=selection[t]
            assert (r,g) in amounts and reps20(g)[p]==p
            coupled.add((r,g,p))
        assert w==0
    assert len(coupled)==2808
    inner={}
    for g,x,y in re.findall(r'if g = (\d+) then \(if b = 0 then (0x[\da-f]+) else (0x[\da-f]+)\)',
                            (LEAN/'Result21.lean').read_text()):
        assert int(g) not in inner
        ws=[int(w,16) for w in (x,y)]
        assert all(w < 2**(128*39) for w in ws)
        inner[int(g)]=np.array([[(w>>(128*i))%2**128 for i in range(39)] for w in ws])
    plan.update(restricted)
    assert inner.keys()==plan.keys()
    info=scan_free21.proposal()
    assert scan_free21.render(info)==(LEAN/'FreeData21.lean').read_text()
    assert matrix20.render()==(LEAN/'MatrixData20.lean').read_text()
    return plan,amounts,coupled,inner,info


def engine(folder):
    src=Path(relax20.__file__).with_suffix('.cpp').read_text()
    def replace(a,b):
        nonlocal src
        assert src.count(a)==1
        src=src.replace(a,b)
    replace('I* result,I* two)', 'I* result,I* two,const I* mask,I* parts,I* common)')
    # Read the unrestricted maxima before base-denominator rounding.
    before='     for(int h=0;h<2;h++)for(int k=0;k<K;k++)'
    replace(before,'''
     int address=u?(v?173:145+q):(v?140+r:28*r+q);
     for(int mode=0;mode<2;mode++) for(int h=0;h<2;h++){
       Vec reduced{};
       for(int b=0;b<140;b++)if(mask[(174*mode+address)*140+b])
         for(int k=0;k<K;k++)reduced.v[k]=max(reduced.v[k],A[0][140*h+b].v[k]);
       for(int k=2;k<K;k++)assert(best[h].v[k]==reduced.v[k]);
     }
'''+before)
    replace(' for(int j=0;j<140;j++){',''' for(int h=0;h<348;h++)for(int k=0;k<K;k++)parts[K*h+k]=layer[h].v[k];
 for(int j=0;j<140;j++){''')
    replace('if(k==0)result', 'common[K*(j*M+b)+k]=z.v[k];\n         if(k==0)result')
    so=Path(folder)/'audit.so'
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-march=native',
                    '-x','c++','-shared','-fPIC','-','-o',str(so)],input=src,text=True,check=True)
    lib=ct.CDLL(str(so)).relax20_scan
    lib.argtypes=[ct.c_int]*4+[ct.c_void_p]*9
    lib.restype=None
    return lib


def masks(w,m):
    h,d,f=m
    x=np.array([[((w>>(3*(5*i+j)))&7)%5==j for j in range(5)] for i in range(5)])
    row=np.r_[np.arange(140)//28,np.arange(5),np.zeros(29,dtype=int)]
    col=np.r_[np.arange(140)%28,np.zeros(5,dtype=int),np.arange(28),0]
    old=h[col]
    new=d[col].copy()
    new[140:145]=f[0]
    new[173]=f[0]
    return np.ascontiguousarray((x[row,:,None]&np.stack((old,new))[:,:,None,:]).reshape(2,174,140),dtype=np.int64)


def audit(lib):
    plan,amounts,coupled,inner,info=data()
    rows={}
    for file in sorted(LEAN.glob('RowValues?Data21.lean')):
        for section in file.read_text().split('private def rowValues21_')[1:]:
            g=int(section.split(' ',1)[0])
            words=[int(w,16) for w in re.findall('0x[0-9a-f]+',section)]
            assert len(words)==10 and g not in rows and max(words)<2**(128*39)
            rows[g]=np.array([[(w>>(128*i))%2**128 for i in range(39)] for w in words]).reshape(2,5,39)
    assert set(rows)==set(plan)
    grids=[Grid(i) for i in range(6)]
    count=Counter()
    examples={}
    def report(key,arr,example):
        arr=np.asarray(arr)
        if not arr.size:return
        count[key]+=arr.size
        count[key+' equal']+=int((arr==0).sum())
        count[key+' negative']+=int((arr<0).sum())
        for label,d in [('min',arr),('max',-arr),('positive',np.where(arr>0,arr,2**60))]:
            idx=np.unravel_index(d.argmin(),arr.shape)
            val=int(d[idx])
            if val<examples.get((key,label),(2**60,))[0]:
                examples[key,label]=(val,tuple(map(int,example(*idx))))
    assert 2*(18*64*400*10**9+3**12*5**9)*12*9**2 < 2**63
    out=np.empty((140,280),dtype=np.int64)
    two=np.empty((2,41,140),dtype=np.int64)
    parts=np.empty((2,174,41),dtype=np.int64)
    common=np.empty((140,280,41),dtype=np.int64)
    for g,w in sorted(plan.items()):
        gr=grids[g//560]
        m=masks(w,info[g])
        a=(P0[0][:,0,:,None]*(154-np.array(signature(g)[1]))+P0[0][:,1,:,None]*154+153)//154
        xs=[gr.mark,gr.x,gr.y,a,out,two,m,parts,common]
        assert all(x.dtype==np.int64 and x.flags.c_contiguous for x in xs)
        assert a.min()>=0 and a.max()<=400*10**9
        lib(gr.n,12,9,41,*(x.ctypes.data for x in xs))
        assert np.array_equal(parts[:,173,2:],inner[g]),g
        assert np.array_equal(parts[:,140:145,2:],rows[g]),g
        count['row lanes']+=10*39
        count['interior lanes']+=2*39
        outer=parts[:,:140]+parts[:,140+np.arange(140)//28]+parts[:,145+np.arange(140)%28]
        branch=outer+parts[:,173:174]
        assert np.array_equal(branch.max(axis=0).T,two[1])
        assert np.array_equal(common.max(axis=1).T,two[0])
        assert (two[0]<=two[1]).all()
        rep=reps20(g)
        ps=np.unique(rep)
        raw=np.array([r for r in range(2,41) if (r,g) in amounts])
        reduced=np.array([amounts[r,g] for r in raw])
        budget=np.full_like(reduced,2**32)
        for row,orig in zip(budget,reduced):
            np.minimum.at(row,rep,orig)
        changed=budget[:,rep]<reduced
        count['allowance entries reduced']+=int(changed.sum())
        count['representatives reduced']+=int(changed[:,ps].sum())
        rr,pp=np.nonzero(changed)
        count['orbits with different entries']+=len(set(zip(rr,rep[pp])))
        assert np.array_equal(two[:,raw,:][:,:,rep],two[:,raw,:])
        common_sel=np.array([[(r,g,p) in coupled for p in ps]for r in raw])
        # Count distinct cached comparisons actually required, skipping
        # selected corners and a row or column used only by selected keys.
        use=np.zeros((len(raw),174),dtype=bool)
        use[:,ps]=~common_sel
        used=use[:,:140].reshape(-1,5,28)
        use[:,140:145]=used.any(2)
        use[:,145:173]=used.any(1)
        use[:,173]=used.any((1,2))
        jobs=2*use.sum(0)*np.repeat([1,8,11,88],[140,5,28,1])
        count['outer maxima']+=int(jobs[:173].sum())
        count['row maxima']+=int(jobs[140:145].sum())
        count['v=0 maxima']+=int(jobs[:140].sum()+jobs[145:173].sum())
        count['interior maxima']+=int(jobs[173])
        for mode,name in enumerate(('old','new')):
            checks=jobs*m[mode].sum(1)
            count[name+' outer candidates']+=int(checks[:173].sum())
            count[name+' interior candidates']+=int(checks[173])
            count[name+' v=0 candidates']+=int(checks[:140].sum()+checks[145:173].sum())
        charge=budget[:,ps]
        prices=branch[:,ps,:][:,:,raw].transpose(0,2,1)
        lower=two[0][raw][:,ps]
        higher=prices.max(axis=0)
        assert np.array_equal(charge,np.where(common_sel,lower,higher)),g
        for flag in (False,True):
            ri,pi=np.nonzero(common_sel==flag)
            rs,p=raw[ri],ps[pi]
            pay=charge[ri,pi]
            totals=prices[:,ri,pi]
            tail=inner[g][:,rs-2]
            outside=outer[:,p,rs]
            assert np.array_equal(totals,tail+outside)
            row=rows[g][:,p//28,rs-2]
            final=parts[:,p,rs]+parts[:,145+p%28,rs]
            assert np.array_equal(totals,tail+row+final)
            def branch_ex(b,j):
                return g,rs[j]-2,tags[rs[j]-2],p[j],b,pay[j],tail[b,j],outside[b,j]
            if not flag:
                report('Separate',pay-totals,branch_ex)
                report('Separate remaining',pay-tail,branch_ex)
                report('Columns',pay-tail-row-final,branch_ex)
                report('Separate peak',pay-totals.max(axis=0),lambda j:branch_ex(totals[:,j].argmax(),j))
                continue
            report('Selection relaxed deficit',totals.max(axis=0)-pay,
                   lambda j:branch_ex(totals[:,j].argmax(),j))
            for j,(r,z) in enumerate(zip(rs,p)):
                keep=np.flatnonzero(np.tile(m[0,z],2))
                costs=common[z,keep,r]
                assert costs.max()==two[0,r,z]==pay[j]
                count['Common nonunique winners']+=int((costs==pay[j]).sum()>1)
                report('Common',pay[j]-costs,
                       lambda h:(g,r-2,tags[r-2],z,keep[h],pay[j],costs[h]))
    assert count['interior lanes']==16302 and count['interior maxima']==996336
    assert count['row lanes']==81510
    assert count['Columns']==878094 and count['Columns negative']==0
    assert count['outer maxima']==3988020 and count['new outer candidates']==45323292
    assert count['Selection relaxed deficit']==2808
    assert examples['Selection relaxed deficit','min'][0]>0
    assert count['Separate']==878094 and count['Common']==200262
    assert count['Separate negative']==count['Common negative']==0
    assert count['Separate peak equal']==439047
    print('Lane is zero-based. Vertex = 28*row + 7*column + block. Mark = 140*branch + vertex.')
    print('Separate tuple: group, lane, ledger tag, vertex, branch, budget, interior, other20')
    print('Common tuple: group, lane, ledger tag, vertex, mark, budget, bill')
    for k,n in count.items():
        print(k,n)
    for (name,kind),(value,case) in sorted(examples.items()):
        if kind=='positive' and examples[name,'min'][0]>0: continue
        print(name,kind,(-value if kind=='max' else value),case)
    print('PASS full 20-layer comparisons and coupled jobs with actual orbit minima')


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        audit(engine(tmp))
