from pathlib import Path
import numpy as np,sys,re
def main(C,src,out):
    cfg=dict(np.load(C/'columns.npz'))
    lean=(src/'PriceData21.lean').read_text()
    header="""namespace Masked26
open OddCoverShape
set_option maxHeartbeats 130000000
set_option maxRecDepth 50000
set_option Elab.async false
"""
    text='import ShadowDef26\n'+header
    for m in [35,77,119,154]:
        P=[int(w,16) for w in re.findall('0x[0-9a-fA-F]+',lean.split(f'private def quoted{m}')[1].split('private def')[0].split('def price')[0])]
        assert len(P)==141
        text+=f'def BK{m} (t : Nat) : Nat × Nat :=\n'
        for t in range(12):
            vals=[]
            for a in [0,1]:
                k=0
                for u in range(12):
                    n=1+t//6+(t//3%2)*(u+1)+t%3
                    k+=(4 if u<2 else 2)*P[n+a*(u+1)]<<(4992*u)
                vals.append(k)
            text+=f'  if t == {t} then ({hex(vals[0])},{hex(vals[1])}) else\n'
        text+='  (0,0)\n'
    text+='def BK : Book := fun m => if m == 0 then fun _ => (0,0) else if m == 35 then BK35 else if m == 77 then BK77 else if m == 119 then BK119 else BK154\n'
    text+='theorem table : weights.all (fun m => (List.range 12).all (tab BK m)) = true := by decide +kernel\n'
    (out/'ShadowBook26.lean').write_text(text+'end Masked26\n')
    for g in [1719,1775]:
        lookup={int(l):n for n,(m,l,t) in enumerate(cfg['keys']) if m==g}
        text='import ShadowBook26\n'+header
        text+=f'theorem valid{g} : valid {g} = true := by decide +kernel\n'
        for b in range(2):
            name=f'X{g}B{b}'
            d=0
            for u in range(12):
                den=20*(18 if u==1 else 3**(u+1))
                d+=sum((den*int(cfg['columns'][lookup[i],b,27,u-1]) if u>0 and i in lookup else 2**60)<<(128*(39*u+i)) for i in range(39))
            text+=f'def cap{name} : Nat := {hex(d)}\n'
            text+=f'theorem paid{name} : verify {g} (decodeV16 27) {b} BK cap{name} = true := by decide +kernel\n'
        (out/f'Shadow26x{g}.lean').write_text(text+'end Masked26\n')

    d=dict(np.load(C/'common24.npz'))
    index={(int(g),int(l)):n for n,(g,l,t) in enumerate(cfg['keys'])}
    parts={(g,r,p):z for g,r,p,z in zip(d['g'],d['r'],d['p'],d['parts'])}
    text='import Prune26\nnamespace CommonCorner26\nopen OddCoverReplay24\ndef extraWitness (e : Entry) : Route26 :=\n'
    nrows,nkeep=0,0
    for g,l,p,q,limit,t in cfg['selected']:
        n=index[g,l]
        Y=[k for k in range(140) if not cfg['flags'][n,k] and k%28==p%28]
        if Y:continue
        assert g in [1719,1775] and p%28==27
        a=cfg['columns'][n,:,27,:].astype(int).sum(1)
        b=cfg['pre'][n,:,p//28].astype(int)
        h=parts[g,l,p][:,0].astype(int)+np.repeat(a+b,140)-int(limit)
        bad=np.flatnonzero(h>0).tolist()
        x=next(k for k in range(140) if not cfg['flags'][n,k] and k//28==p//28)
        text+=f'  if e.g == {g} && e.tag == {t} && e.key == {p} then ({2*n},{x},27,{bad}) else\n'
        nrows+=1
        nkeep+=len(bad)
    assert nrows==18 and nkeep==52
    print('fallback',nrows,'left',nkeep)
    (out/'ExtraRoutes26.lean').write_text(text+'  (0,140,140,[])\nend CommonCorner26\n')
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
