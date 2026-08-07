"""Verify mult-by-2 isomorphism and study the linearized independence problem.

D2 = {q, 2q-4, 2q-2, 2q-1, 2q+3} U [2q+5, (5q-1)/2]  on Z_{5q}
Lambda (allowed cyclic distances) = [1, 2q+4] \ {q, 2q-4, 2q-2, 2q-1, 2q+3}

Linearized: S subset of [0, 4q+8], pairwise integer diffs avoid
F = {q, 2q-4, 2q-2, 2q-1, 2q+3} U [2q+5, 3q-5] U {3q-3, 3q+1, 3q+2, 3q+4, 4q}
Claim: max |S| = q+1.
"""
import sys
from functools import lru_cache
from conj2_check import distances


def D2(q):
    return sorted({q, 2*q-4, 2*q-2, 2*q-1, 2*q+3} | set(range(2*q+5, (5*q-1)//2 + 1)))


def check_iso(q):
    n = 5 * q
    t = q + 2
    D = set(distances(t))
    D2set = set()
    for d in D:
        x = 2 * d % n
        D2set.add(min(x, n - x))
    return sorted(D2set) == D2(q)


def forbidden_linear(q):
    F = {q, 2*q-4, 2*q-2, 2*q-1, 2*q+3, 3*q-3, 3*q+1, 3*q+2, 3*q+4, 4*q}
    F |= set(range(2*q+5, 3*q-5+1))
    return F


def check_forbidden(q):
    """F should equal: diffs delta in [1,4q+8] whose cyclic distance is in D2."""
    n = 5 * q
    D2set = set(D2(q))
    F = {d for d in range(1, 4*q+9) if min(d % n, (n - d) % n) in D2set}
    return F == forbidden_linear(q)


def max_linear_set(q, extra_forbidden=(), forced=(), window=None):
    """Exact max F-avoiding subset of [0, window] via branch & bound (fast enough)."""
    N = window if window is not None else 4*q+8
    F = forbidden_linear(q) | set(extra_forbidden)
    # greedy-ish DFS with memo on (position, tuple of recent choices) won't work
    # (constraints reach back 4q). Use ILP-style via SAT instead.
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF
    from pysat.solvers import Cadical195
    verts = list(range(N + 1))
    best = None
    k = len(verts)
    # binary search on size
    lo, hi = 1, N + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2 if lo + 1 < hi else hi
        cnf = CNF()
        for x in verts:
            for f in F:
                if x + f <= N:
                    cnf.append([-(x+1), -(x+f+1)])
        for f in forced:
            cnf.append([f+1])
        card = CardEnc.atleast(lits=[v+1 for v in verts], bound=mid,
                               top_id=N+1, encoding=EncType.mtotalizer)
        cnf.extend(card.clauses)
        with Cadical195(bootstrap_with=cnf) as s:
            if s.solve():
                model = set(s.get_model())
                best = sorted(v for v in verts if (v+1) in model)
                lo = mid
            else:
                hi = mid - 1
        if lo == hi:
            break
    return lo, best


if __name__ == "__main__":
    for q in [int(x) for x in sys.argv[1:]]:
        ok1 = check_iso(q)
        ok2 = check_forbidden(q)
        size, wit = max_linear_set(q)
        print(f"q={q}: iso_ok={ok1} forb_ok={ok2} max_linear={size} (q+1={q+1})")
        print(f"   witness: {wit}")
