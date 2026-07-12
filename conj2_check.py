"""Verify Conjecture 2 (Przybocki et al.) with pure PySAT, and explore structure.

Conjecture 2: for odd t >= 17, the circulant graph on n = 5t-10 vertices with
distances D = [t-4, t-3] U [t+1, (3t-9)/2] U {(3t-5)/2} U {2t-4}
is doubly saturated R(3,t)-good.
"""
import sys
from math import gcd
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Cadical195


def distances(t):
    D = [t - 4, t - 3] + list(range(t + 1, (3 * t - 9) // 2 + 1))
    D += [(3 * t - 5) // 2, 2 * t - 4]
    return sorted(D)


def build_adj(n, D):
    adj = {i: set() for i in range(n)}
    for i in range(n):
        for d in D:
            adj[i].add((i + d) % n)
            adj[(i - d) % n].add(i)
            adj[(i + d) % n].add(i)
            adj[i].add((i - d) % n)
    return adj


def has_indep_set(adj, verts, k):
    """SAT: is there an independent set of size >= k inside verts (induced)?"""
    verts = list(verts)
    if k <= 0:
        return True
    if k > len(verts):
        return False
    v2l = {v: i + 1 for i, v in enumerate(verts)}
    cnf = CNF()
    vs = set(verts)
    for u in verts:
        for w in adj[u]:
            if w in vs and v2l[u] < v2l[w]:
                cnf.append([-v2l[u], -v2l[w]])
    card = CardEnc.atleast(lits=list(v2l.values()), bound=k,
                           top_id=len(verts), encoding=EncType.mtotalizer)
    cnf.extend(card.clauses)
    with Cadical195(bootstrap_with=cnf) as s:
        return s.solve()


def check(t):
    assert t % 2 == 1 and t >= 17
    n = 5 * t - 10
    D = distances(t)
    adj = build_adj(n, D)
    N0 = adj[0]
    anti0 = set(range(1, n)) - N0

    tri_free = all(not (adj[u] & N0) for u in N0)
    # alpha(G) < t  iff no I_{t-1} inside anti-neighborhood of 0 (vertex-transitive)
    good = tri_free and not has_indep_set(adj, anti0, t - 1)
    # maximality: every non-edge {0,d} has a common neighbor
    maximal = all((adj[i] & N0) for i in range(1, n // 2 + 1) if i not in N0)
    # deletion-criticality: for each d in D, an I_{t-2} among common non-nbrs of 0,d
    del_crit = all(
        has_indep_set(adj, anti0 - adj[d] - {d}, t - 2) for d in D
    )
    return dict(t=t, n=n, deg=len(N0), tri_free=tri_free, good=good,
                maximal=maximal, del_crit=del_crit,
                doubly_saturated=tri_free and good and maximal and del_crit)


def canonical_forms(t, top=6):
    """Multiply D by units mod n; report normalized distance sets, most structured first."""
    n = 5 * t - 10
    D = set(distances(t))
    best = []
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        Du = sorted(min(u * d % n, n - u * d % n) for d in D)
        # structure score: number of consecutive runs (fewer = more interval-like)
        runs = 1 + sum(1 for a, b in zip(Du, Du[1:]) if b != a + 1)
        best.append((runs, u, tuple(Du)))
    best.sort()
    seen = set()
    out = []
    for runs, u, Du in best:
        if Du in seen:
            continue
        seen.add(Du)
        out.append((runs, u, Du))
        if len(out) >= top:
            break
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "check":
        for t in [int(x) for x in sys.argv[2:]]:
            print(check(t), flush=True)
    elif mode == "canon":
        t = int(sys.argv[2])
        n = 5 * t - 10
        print(f"t={t} n={n} D={distances(t)}")
        for runs, u, Du in canonical_forms(t):
            print(f"  runs={runs} mult={u}: {list(Du)}")
