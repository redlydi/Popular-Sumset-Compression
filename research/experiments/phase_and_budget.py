"""Exact finite arithmetic for Sections 2-6 of pscc-III.tex."""
from fractions import Fraction as F
from itertools import product
import json


def primitive(x, q):
    """Integral from 0 to x of the period-one indicator ||t|| <= q."""
    a = x // 1
    t = x-a
    return 2*q*a + min(t, q) + max(0, t-(1-q))


def measure(m, q, phase):
    # For offsets 1,m and phases phase,2*phase, integrate over a single
    # lift [phase-q,phase+q] of the first constraint.
    lo = m*(phase-q)-2*phase
    hi = m*(phase+q)-2*phase
    return (primitive(hi, q)-primitive(lo, q))/m


def frequency():
    q = F(1, 25)
    phases = [F(i, 8) for i in range(8)]
    m = 100003
    R = m-1  # shortest relation between 1,m has max coefficient m
    lower = q*q-4/(q*R)
    assert lower > 0
    values = [measure(m, q, t) for t in phases]
    assert all(lower <= v <= 2*q for v in values)
    # A forbidden relation can make the prescribed phases impossible.
    assert measure(5, q, F(1, 8)) == 0
    return dict(bound=str(lower), measures=list(map(str, values)),
                forbidden_offsets=[1, 5], forbidden_phases=['1/8', '1/4'],
                forbidden_measure=0)


def offsets():
    # Exhaust all nonempty subsets of Q, and compute the Cauchy bound
    # by direct summation over W x W. No random frequencies here.
    count = 0
    for m in range(1, 12):
        W = range((m+1)//2)
        for mask in range(1, 1 << m):
            X = {i for i in range(m) if mask >> i & 1}
            sums = {x+w for x in X for w in W}
            total = sum(len(X & {x+a-b for x in X})
                        for a in W for b in W)
            assert total * len(sums) >= (len(X)*len(W))**2
            count += 1
    return count


def two_steps():
    # All partitions into three labelled pieces and a residual for the
    # specified six-point example. Test both endpoints of every kept pair.
    A = [-11, -7, -1, 0, 3, 5]
    n = len(A)
    pairsets = {s: {x for x in A if s-x in A}
                for s in {x+y for x in A for y in A}}
    targets = pivots = 0
    for code in product(range(4), repeat=n):
        parts = [{x for x, z in zip(A, code) if z == i} for i in range(4)]
        for delta in [F(1, 4), F(1, 2), F(2, 3)]:
            xi = delta/8
            active = {}
            for s, partners in pairsets.items():
                if len(partners) < delta*n or len(parts[3] & partners) >= xi*n:
                    continue
                active[s] = {i for i in range(3) if parts[i] and
                             len(parts[i] & partners) >= xi*len(parts[i])}
            edges = {(i,j) for I in active.values() for i in I for j in I}
            groups = {}
            for s, I in active.items():
                assert sum(len(parts[i]) for i in I) >= delta*n/2
                p = next((p for p in groups if active[p] & I), s)
                groups.setdefault(p, []).append(s)
            assert delta*len(groups) <= 2
            pivots += len(groups)
            for p, V in groups.items():
                J = set.union(*(active[s] for s in V))
                Y = set.union(*(parts[i] for i in J))
                for s in V:
                    targets += 1
                    assert active[p] & active[s]
                    assert sum(s-x in Y for x in Y) >= delta*n/2
                    for i in active[s]:
                        for j in active[p]:
                            assert any((i,h) in edges and (h,j) in edges
                                       for h in J)
    return dict(assigned=targets, groups=pivots)


def budget():
    assert F(1, 9) < F(2, 17)
    assert 6*F(2, 17) < 1-2*F(2, 17)
    assert (1+9)/2 == 5
    assert 1+F(5, 2)+1 == F(9, 2)
    for D in range(1, 101):
        H = 1 << D
        assert sum((j+1)*(H >> j) for j in range(D)) == 4*H-2*(D+2)
        # Exact recurrence in log units with log 8=3, log 4=2.
        for b in (1, 7, 61):
            for P in (1, 3, 1000):
                C0, loss = 2+6+4*P*b, 0
                for j in range(D):
                    loss += 3+P*(j+1)*b
                    assert loss <= C0*(2 << j)
                    loss = 2*loss+2
                    assert loss <= C0*(2 << j)
    return dict(depths=100, recurrences=900)


if __name__ == '__main__':
    print(json.dumps(dict(frequency=frequency(), merges=offsets(),
                          components=two_steps(), budget=budget()), indent=2))
