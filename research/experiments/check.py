"""Run with python3 check.py. All subset minima are exact."""
from itertools import combinations
from collections import Counter
import json, math

def counts(A):
    return Counter(a+b for a in A for b in A)

def solve(A):
    C=counts(A)
    out={}
    for k in range(len(A)+1):
        for B in combinations(A,k):
            S=counts(B)
            threshold=1+max((v for s,v in C.items() if s not in S),default=0)
            for t in range(threshold,len(A)+1):
                out.setdefault(t,k)
        if 1 in out: break
    return out

cases=0
worst={}
for n in range(1,12):
    for rest in combinations(range(1,11),n-1):
        A=(0,)+rest
        opt=solve(A)
        cases+=n
        for t,k in opt.items():
            assert 0<=k<=n and (t==1 or opt[t-1]>=k)
            if t==(n+1)//2 and (n not in worst or k>worst[n][0]):
                worst[n]=(k,A)
carry=[]
for k in range(1,9):
    n=4**k
    best={0:1}
    for i in range(2*k):
        tmp=Counter()
        for d,v in best.items():
            for j in (-1,0,1):
                z=d+j*2**i
                tmp[z]=max(tmp[z],v*(2 if j==0 else 1))
        best=tmp
    D=(n-1)//3
    assert best[D]==2**k
    carry.append([n,n-D,best[D]])
a=4/math.pi-1
b=a+3
t=(math.sqrt(1+4*a*b)-1)/(2*b)
print(json.dumps(dict(sets=1024,thresholds=cases,half_worst=worst,
    carry=carry,K=(1-t*t)**(-.5)),indent=1))
