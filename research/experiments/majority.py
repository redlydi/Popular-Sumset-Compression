"""Exact integer checks for the second PSCC session. Python 3, no dependencies."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import gcd
import json

def counts(A):
    return Counter(x+y for x in A for y in A)

def checks(A):
    n=len(A)
    C=counts(A)
    S={s for s in C if 2*C[s]>n}
    P={s:{x for x in A if s-x in A} for s in S}
    total=0
    for s in S:
        for t in S:
            actual=sum(t-a in A and s-t+a in A for a in A)
            assert actual==len(P[s]&P[t])>=C[s]+C[t]-n>0
            total+=1
    # Uniform mixture g over all majority targets. Exact unnormalized payoff.
    if S:
        h={}
        den=len(S)
        for x,m in Counter(s-a for a in A for s in S).items():
            h[x]=Fraction(1) if 3*m>=2*den else Fraction(m,2*(den-m))
        val=sum(h[x]*(int(x in A)+Fraction(m,den)-1)
                for x,m in Counter(s-a for a in A for s in S).items())
        assert val>=2*Fraction(sum(C[s] for s in S),den)-n
    # Exact optimum by enumeration, using bit masks for ordered sums.
    goal=(1<<len(S))-1
    ids={s:1<<j for j,s in enumerate(sorted(S))}
    labels={(x,y):ids.get(x+y,0) for x in A for y in A}
    for k in range(n+1):
        for B in combinations(sorted(A),k):
            hit=0
            for i,x in enumerate(B):
                for y in B[i:]:
                    hit|=labels[x,y]
            if hit==goal:
                return total,k

def model(A):
    C=counts(A)
    D={s-t for s in C for t in C}
    M=10*len(D)
    # Finite rational witness for each test, selected by exact residue tests.
    den=max(101,2*max(D)+3)
    for j in range(1,den):
        p=(den*37//83+j)%den
        if gcd(p,den)!=1: continue
        if all(min(p*d%den,(-p*d)%den)*M>2*den for d in D if d):
            break
    else:
        # Adjust denominator if this particular rational grid has no witness
        den=M*max(D)+1
        p=3*max(D)
        assert all(min(p*d%den,(-p*d)%den)*M>2*den for d in D if d)
    f={x:M*(p*x%den)//den for x in A}
    images={s:Counter() for s in C}
    back={}
    for x in A:
        for y in A:
            q=f[x]+f[y]
            assert back.setdefault(q,x+y)==x+y
            images[x+y][q]+=1
    assert len(set(f.values()))==len(A)
    for s,h in images.items():
        assert len(h)<=4 and 4*max(h.values())>=C[s]
    return max(map(len,images.values()))

def run():
    totals=Counter()
    maxima={}
    for a in range(1,1<<14,2):
        A={i for i in range(14) if a>>i&1}
        pairs,k=checks(A)
        totals['sets']+=1
        totals['anchor_pairs']+=pairs
        if k>maxima.get(len(A),[-1])[0]:
            maxima[len(A)]=[k,sorted(A)]
    from random import Random
    rng=Random(708)
    images=Counter()
    for _ in range(300):
        A={rng.randrange(-5,6)+100*rng.randrange(-4,5)+10000*rng.randrange(-3,4)
           for _ in range(20)}
        images[model(A)]+=1
    return dict(counts=totals,majority_worst=maxima,model_max_lift_histogram=images)

if __name__=='__main__':
    print(json.dumps(run(),indent=1,sort_keys=True))
