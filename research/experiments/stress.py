"""Finite stress tests of the geometric and minimax steps. Standard Python 3."""
from fractions import Fraction as Q
from itertools import product,combinations
from random import Random
from collections import Counter

def game():
    # Test every vertex of capped simplex for all small strict-majority sets.
    # This tests the inequality pointwise at many weights, not minimax by enumeration.
    cases=0
    for code in range(1,1<<10,2):
        A={i for i in range(10) if code>>i&1}
        n=len(A)
        S=[s for s,v in Counter(a+b for a in A for b in A).items() if 2*v>n]
        for m in range(1,len(S)+1):
            for T in combinations(S,m):
                g=Counter(s-a for s in T for a in A)
                h={x:Q(1) if 3*v>=2*m else Q(v,2*(m-v)) for x,v in g.items()}
                lhs=sum(h[x]*(int(x in A)+Q(v,m)-1) for x,v in g.items())
                rhs=2*sum(Q(v,m) for x,v in g.items() if x in A)-n
                assert lhs>=rhs>0
                assert 2*sum(h.values())<=3*n
                cases+=1
    return cases

def geometry():
    # Exact extremal aligned-box counts for small ranks, including b_i=1.
    rng=Random(708)
    cases=0
    max_inflation=Q(1)
    min_common=Q(1)
    for r in range(1,81):
        for _ in range(100):
            inflation=Q(1)
            common=Q(1)
            for i in range(r):
                l=rng.choice([1,2,10*r,30*r,91*r,rng.randint(1,10000)])
                b=1<<rng.randrange((1+l//(10*r)).bit_length())
                w=2*l+1
                boxes=(w+2*(b-1))//b
                inflation*=Q(boxes*b,w)
                common*=Q(w-b+1,w)
            assert inflation<2 and common>=Q(1,2)
            min_common=min(min_common,common)
            max_inflation=max(max_inflation,inflation)
            cases+=1
    return cases,float(max_inflation),float(min_common)

def budgets():
    # Both orientations, including odd lengths. Sizes in powers of two.
    checks=0
    for m in range(1,513):
        d=0
        while 8*d+8<=m-2:
            k=4*d
            for old in {m//2, (m+1)//2, m//2-k, (m+1)//2+k}:
                new=m//2-k-4
                moved=old-new
                assert 0<=new<=old<=m and moved<=2*k+6
                assert -k-(2*k+12)+moved<=-k-4
                assert abs(2*new-m)<=2*(k+5)
                checks+=1
            d+=1
        assert 8*d>m-10
    return checks
print('capped distribution tests',game())
print('box tests, maximum inflation, minimum common fraction',*geometry())
print('bit budget tests',budgets())
