from soporte import *
def grouped(profile,L=7,mode=1,H={},order=[0,1,2,3,4,5,6],knew=None,checkrows=None):
    p8,p9,k8,k9,k17=profile
    P=(7,11,13,17,19,p8,p9)
    K=(2,4,4,k17,8,k8,k9)
    if knew is not None:K=knew
    P=tuple(P[j]for j in order)
    K=tuple(K[j]for j in order)
    def cap(i):
        q=P[i]
        return F(q-1)/(q-1-K[i]*scale(q))
    def scale(q):return 1-F(1,q**H[q]) if q in H else F(1)
    J=max(K)
    def nil():return [F(0)]*(J+1)
    def gen(i,k):
        if i==0:
            yield (),1,F(1)
            return
        q=P[i-1]; C=cap(i-1)
        for x in range(1,min(k,H.get(q,k)+2)):
            prob=1-C/q if x==1 else (C/q**(x-1) if x==1+H.get(q,0)else C*(q-1)/q**x)
            for v,m,r in gen(i-1,1+(k-1)//x):
                yield v+(x,),m*x,r*prob
    d=F(0)
    rest=[nil(),nil()];rows=[]
    for i,(p,k) in enumerate(zip(P,K)):
        den=F(p-1)/scale(p)-k
        labels=[(nil(),nil()) for j in range(1+min(i,L))]
        mass=[F(0),F(0)]
        for a in range(1+(i>0)):
            mu=F(1)
            for j in range(i):
                q=P[j]; c=cap(j)
                if j==0:mu*=1-c/q if not a else c/q+c*scale(q)/(q-1)
                else:mu*=1+c*scale(q)/(q-1)
            mass[a]=mu
            rest[a][1]+=mu/den
            for h,row in enumerate(labels):
                x=F(1) if not i else cap(0)/7 if a else 1-cap(0)/7
                if h==1 and not a:x=F(0)
                elif h>=2:
                    q=P[h-1];x*=cap(h-1)/q
                row[a][1]+=x/den
                rest[a][1]-=x/den
        d+=(sum(mass)-k)/den
        for v,m,r in gen(i,k):
            a=int(bool(i and v[0]>1))
            d+=r*(k-m)/den
            l,b=divmod(k,m)
            h=int(b>0) if mode==0 else (0 if mode==1 else F(b,m))
            frac=F(b-h,m-1) if m>1 else F(0)
            def adjust(row,count,f):
                w=r*count/den
                row[1]-=w; row[l]+=w*(1-f)
                if f:row[l+1]+=w*f
            adjust(labels[0][a],1,h)
            used=1
            for z,x in enumerate(v[:L]):
                if x>1:
                    adjust(labels[z+1][a],1,frac); used+=1
            adjust(rest[a],m-used,frac)
        if not i:
            rows.extend([(nil(),[x*w for x in labels[0][0]]) for w in (F(6,7),F(1,7))])
        else:rows.extend(labels)
    assert 0<=d<1
    if checkrows is not None:checkrows.append([(a,j) for a in range(2)for j in range(1,J+1) if rest[a][j]])
    for a in range(2):
        for j in range(1,J+1):
            if rest[a][j]:
                pair=(nil(),nil());pair[a][j]=rest[a][j];rows.append(pair)
    coef=np.array([[[up(x*S/(1-d)) for x in z] for z in r] for r in rows],dtype=np.int64)
    assert coef.min()>=0 and sum(map(int,coef.flat))<2*S and len(rows)<=90
    ans= coef@np.maximum(0,np.arange(200)-np.arange(J+1)[:,None]),int(coef.sum())
    #assert np.abs(ans[0].sum(0)-prices(profile)[0].sum(0)).max()<60000
    return ans
