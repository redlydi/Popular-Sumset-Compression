"""Finite checks for hierarchical-templates.md. Python 3.12, standard library."""
from collections import Counter, defaultdict
from itertools import product
import json
from random import Random


def subsets(n):
    for mask in range(1, 1 << n):
        yield tuple(i for i in range(n) if mask >> i & 1)


def exhaustive():
    cases = patterns = tuples = failures = 0
    for A in subsets(6):
        n = len(A)
        for mask in subsets(n):
            C = tuple(A[i] for i in mask)
            r = Counter(c + a for c in C for a in A)
            for X in subsets(4):
                cases += 1
                grouped = defaultdict(list)
                for x, c, d in product(X, C, C):
                    grouped[c-x, d-x].append(x)
                    tuples += 1
                # Check conditional uniformity, then count bad draws for each s.
                bad = Counter()
                for T, origins in grouped.items():
                    patterns += 1
                    Z = [z for z in X if all(z+t in C for t in T)]
                    assert origins == Z
                    g = Counter(c-z for c in C for z in Z)
                    # Use a stronger finite cutoff to exercise pruning.
                    # rho=1/3 and eta=1/2. Test the transport inequality
                    # whenever at least n/4 generating c have this degree.
                    for y in {s-z for s in r for z in Z}:
                        average_numerator = sum(r[y+zz] for zz in Z)
                        for z in Z:
                            if not r[y+z]:
                                continue
                            good = [c for c in C if y+z-c in A and
                                    3*g[c-z] >= len(Z)]
                            assert 3*average_numerator >= len(good)*len(Z)
                            if all(y-t not in A for t in T):
                                bad[y+z] += 1
                                if 4*len(good) >= n:
                                    failures += 1
                                    assert 24*sum(24*r[y+zz] >= n
                                                  for zz in Z) >= len(Z)
                for s in r:
                    assert bad[s] == len(X)*(len(C)-r[s])**2
    return dict(cases=cases, patterns=patterns, generating_tuples=tuples,
                transported_failures=failures)


def demo(seed, k, percent):
    # A finite aligned grid. Fixed offsets, no random-frequency estimate.
    # X_j are the full feasible sets. No size/pruning theorem is assumed.
    rng = Random(seed)
    N, M = 65536, 256
    D = len(k)-1
    H = 1 << D
    assert M % H == 0
    A = {a for a in range(N) if rng.randrange(100) < percent}
    lo, hi = N//2, 3*N//2-1
    # S is an interval of N targets. Every target has >= n/8 ordered pairs.
    assert 8*(N//2 - 2*(N-len(A))) >= len(A)
    T, X, E = [], [], []
    Xnext = set(range(N))
    for j, count in enumerate(k):
        shifts = rng.sample(range(-N//32, N//32), count)
        T.append(shifts)
        retained = {x for x in Xnext if all(x+t in A for t in shifts)}
        assert retained
        X.append(retained)
        # S-X is an interval since the length of S exceeds the span of X.
        E.append({y for y in range(lo-max(retained), hi-min(retained)+1)
                  if all(y-t not in A for t in shifts)})
        Xnext = {x for x in retained if x+(1 << j) in retained}
    roots = {}
    for x in sorted(X[D], key=lambda x: (abs(x-N//2), x)):
        if x % H == 0:
            roots.setdefault(x % M, x)
    if len(roots) < M//H:
        return dict(seed=seed, percent=percent, shifts=k,
                    empty_blocks=M//H-len(roots), top_size=len(X[D]))
    left, right, partner = set(), set(), []
    for j in range(D+1):
        for x in roots.values():
            for offset in range(0, H, 1 << j):
                assert x+offset in X[j]
                left.update(x+offset+t for t in T[j])
        Y = (range(lo-N+1, hi+1) if j == 0 else
             E[j-1] | {y+(1 << (j-1)) for y in E[j-1]})
        selected = {}
        for y in Y:
            if y % M < 1 << j:
                for t in T[j]:
                    if y-t in A:
                        selected[y] = t
                        right.add(y-t)
                        break
        partner.append(selected)
    assert left <= A and right <= A
    hits = [0]*(D+1)
    missed = []
    for s in range(lo, hi+1):
        root = roots[s % M // H * H]
        for j in range(D+1):
            x = root + ((s % H) >> j << j)
            y = s-x
            assert y % M < 1 << j
            if y in partner[j]:
                t = partner[j][y]
                assert x+t in left and y-t in right
                assert (x+t)+(y-t) == s
                hits[j] += 1
                break
            assert y in E[j]
        else:
            assert s-root in E[D]
            missed.append(s)
    B = left | right
    before = len(B)
    central = sorted(A, key=lambda a: (abs(a-N//2), a))
    for s in missed:
        a = next(a for a in central if s-a in A)
        B.update((a, s-a))
    # Independent sumset reconstruction with integer bit masks.
    assert B <= A
    mask = sum(1 << x for x in B)
    sums = 0
    for x in B:
        sums |= mask << x
    assert (sums >> lo) & ((1 << N)-1) == (1 << N)-1
    return dict(seed=seed, percent=percent, n=len(A), targets=N, shifts=k,
                centers=list(map(len, X)), failure_sizes=list(map(len, E)),
                hits=hits, path_misses=len(missed), left=len(left),
                right=len(right), before=before, after=len(B))


if __name__ == '__main__':
    print(json.dumps(dict(exhaustive=exhaustive(),
                          shortfall=demo(732488, [1, 2, 4, 8], 84),
                          demos=[demo(732488, [1, 2, 4, 8], 90),
                                 demo(444596, [1, 1, 1, 2], 84),
                                 demo(1123, [1, 4, 9, 8], 95)]), indent=2))
