"""Reject malformed inputs without changing any saved source or budget."""
from pathlib import Path
import sys
import later24 as A

def reject(label, action):
    try:
        action()
    except AssertionError:
        print('PASS rejected',label,flush=True)
        return
    raise RuntimeError('accepted '+label)

def main(root):
    A.LEAN=root/'Lean'
    sys.path.insert(0,str(root/'exact'))
    import primary16 as P
    A.P=P
    tasks=list(A.all_tasks())
    assert len(tasks)==2216
    label,data,rows=next(t for t in tasks if t[0]=='ordinary')
    record=rows[0]
    key,minimum,maximum,picks,packed=record
    A.audit((label,data,rows))
    def adjust(z):
        return key,minimum,maximum,picks,z
    reject('nonzero padding',lambda:A.decode(adjust(packed|(1<<58))))
    reject('shifted minimum-reserve witness',lambda:A.decode((key,minimum,maximum,(picks%140)+140*int(A.decode(record)[1].argmax()),packed)))
    cost,reserve=A.decode(record)
    t=next(i for i in range(140) if i!=picks%140 and i!=picks//140)
    tiny=adjust(packed-(int(cost[t])<< (64*t+21)))
    # Both reported extrema still hold. Only evaluating the bill detects this.
    A.decode(tiny)
    reject('cost deleted at a noncritical vertex',lambda:A.audit((label,data,[tiny])))
    more=adjust(packed+(1<<(64*t)))
    A.decode(more)
    reject('one extra unit of reserve',lambda:A.audit((label,data,[more])))
    A.LIMIT[11]=2**30
    reject('incorrect secondary selection',lambda:list(A.all_tasks()))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use assertions')
    main(Path(sys.argv[1]).resolve())
