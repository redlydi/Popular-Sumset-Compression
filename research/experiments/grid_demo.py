"""Finite implementation of the bad-index recursion on one full binary tile.

Tiny trial schedules exercise reassignments. These are not the conservative
asymptotic budgets in the proof. Only python3 is required.
"""
import json
from random import Random

def run(bits,kind):
    rng=Random(708+bits)
    M=1<<bits
    base=M-1
    if kind=='periodic':
        A={i for i in range(2*M) if i%7 not in (0,1)}
    elif kind=='holes':
        A={i for i in range(2*M) if (i%M)<(7*M)//10}
    else:
        A={i for i in range(2*M) if rng.randrange(10)<7}
    # Marginal check for every shift Y and X-base, 0..M-1.
    present=sum(i in A for i in range(M))
    minimum=present
    for i in range(M-1):
        present+=int(i+M in A)-int(i in A)
        minimum=min(minimum,present)
    assert 2*minimum>M
    B=set()
    stats=[]
    def visit(targets,depth,left):
        if not targets: return
        while len(stats)<=depth:
            stats.append(dict(nodes=0,targets=0,trials=0,insertions=0))
        stat=stats[depth]
        stat['nodes']+=1
        stat['targets']+=len(targets)
        mask=(1<<left)-1
        rows={base+(t&mask):0 for t in targets}
        cols={t&~mask:0 for t in targets}
        left_bad=[]
        right_bad=[]
        h=0
        remaining=set(targets)
        while remaining:
            a=rng.randrange(M)
            h+=1
            stat['trials']+=1
            before=len(B)
            for x in rows:
                if x-a in A:
                    rows[x]+=1
                    B.add(x-a)
            for y in cols:
                if y+a in A:
                    cols[y]+=1
                    B.add(y+a)
            stat['insertions']+=len(B)-before
            remaining={t for t in remaining if
                       base+(t&mask)-a not in A or (t&~mask)+a not in A}
            if depth<3 and h>=2*depth+1: break
            assert h<10000
        for t in remaining:
            x,y=base+(t&mask),t&~mask
            assert x+y==base+t and rows[x]+cols[y]<=h
            if rows[x]*2<=h:
                left_bad.append(t)
            else:
                assert cols[y]*2<=h
                right_bad.append(t)
        visit(left_bad,depth+1,bits//2+depth+1)
        visit(right_bad,depth+1,bits//2-depth-1)
    visit(range(M),0,bits//2)
    assert B<=A
    # Independent sumset reconstruction via binary bit masks
    one=sum(1<<x for x in B)
    sums=0
    for x in B:
        sums|=one<<x
    covered=((sums>>base)&((1<<M)-1)).bit_count()
    assert covered==M
    return dict(model=kind,n=len(A),size=len(B),tile=M,covered=covered,
                min_available=minimum,stages=stats)
print(json.dumps([run(bits,k) for bits in (10,14,18)
                  for k in ('periodic','holes','random')],indent=1))
