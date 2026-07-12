"""Comprehensive verification of every component of the Conjecture 2 proof.

D2 picture: n = 5q, D2 = {q, 2q-4, 2q-2, 2q-1, 2q+3} U [2q+5, (5q-1)/2], q odd >= 15.

 V1: iso: ||2d|| in D2 <=> ||d|| in D  (D = paper's distance set for t = q+2)
 V2: triangle-freeness of Circ(5q, D2)
 V3: maximality: every non-distance g has c with ||c|| in D2, ||c-g|| in D2
 V4: deletion certificates (templates) for every d2 in D2
Run via run_verify.py.
"""
from conj2_check import distances
from conj2_linear import D2


def norm(x, n):
    x %= n
    return min(x, n - x)


def check_iso(q):
    n, t = 5 * q, q + 2
    D = set(distances(t))
    D2s = set(D2(q))
    return all((norm(2 * d, n) in D2s) == (norm(d, n) in D) for d in range(1, n))


def check_trifree(q):
    n = 5 * q
    D2s = set(D2(q))
    A = sorted({d for d in range(1, n) if norm(d, n) in D2s})
    Aset = set(A)
    return not any((x + y) % n in Aset for x in A for y in A)


def check_maximality(q):
    n = 5 * q
    D2s = set(D2(q))
    for g in range(1, n):
        if norm(g, n) in D2s:
            continue
        if not any(norm(c, n) in D2s and norm(c - g, n) in D2s for c in range(n)):
            return False, g
    return True, None


def vertex(x, i, q):
    return (x + i * q) % (5 * q)


def cert_q(q):
    """d2 = q. S_0 = {0,1,3}; chains 1,2,4 -> {0}, 3 -> {4};
       mids [5,q-5] -> {4}; q-4 -> {3}; q-3 -> {4}; q-2, q-1 -> {3}."""
    S = [vertex(0, 0, q), vertex(0, 1, q), vertex(0, 3, q)]
    tau = {1: 0, 2: 0, 3: 4, 4: 0, q - 4: 3, q - 3: 4, q - 2: 3, q - 1: 3}
    for x in range(5, q - 4):
        tau[x] = 4
    S += [vertex(x, i, q) for x, i in tau.items()]
    return S, (0, q)


def cert_near(q, e):
    """d2 = 2q - e, e in {1,2,4}. S_0 = {0,2}; S_{q-e} = {4,1};
       chains 1,2,4 (and 3 if e=1) -> {1}; all other chains -> {0}."""
    S = [vertex(0, 0, q), vertex(0, 2, q), vertex(q - e, 4, q), vertex(q - e, 1, q)]
    ones = {1, 2, 4} | ({3} if e == 1 else set())
    for x in range(1, q):
        if x == q - e:
            continue
        S.append(vertex(x, 1 if x in ones else 0, q))
    return S, (0, 2 * q - e)


CERT_15_37 = {0: [0, 3], 1: [4], 2: [4], 3: [3], 4: [4], 5: [3], 6: [3],
              7: [2, 4], 8: [4], 9: [4], 10: [3], 11: [3], 12: [3], 13: [3],
              14: [2]}


def cert_far(q, k):
    """d2 = 2q + k, k in {3} u [5, (q-1)/2].  S_0 = S_k = {0,2};
       chains in (0,k) u (k, q-5] -> {1}; chains [q-4, q-1] -> {0}.
       Requires k <= q-9 (true for q >= 17); bespoke table for (q,k)=(15,7)."""
    if q == 15 and k == 7:
        return [vertex(x, i, q) for x, ii in CERT_15_37.items() for i in ii], (0, 37)
    S = [vertex(0, 0, q), vertex(0, 2, q), vertex(k, 0, q), vertex(k, 2, q)]
    for x in range(1, q):
        if x == k:
            continue
        S.append(vertex(x, 0 if x >= q - 4 else 1, q))
    return S, (0, 2 * q + k)


def check_cert(q, S, edge):
    n = 5 * q
    D2s = set(D2(q))
    if len(S) != len(set(S)) or len(S) != q + 2:
        return f"size {len(S)}"
    bad = {frozenset((u, v)) for ii, u in enumerate(S) for v in S[ii + 1:]
           if norm(u - v, n) in D2s}
    return "ok" if bad == {frozenset(edge)} else f"bad pairs {sorted(map(sorted, bad))}"


def check_all_certs(q):
    results = {'q': check_cert(q, *cert_q(q))}
    for ee in (1, 2, 4):
        results[f'2q-{ee}'] = check_cert(q, *cert_near(q, ee))
    ks = [3] + list(range(5, (q - 1) // 2 + 1))
    for k in ks:
        results[f'2q+{k}'] = check_cert(q, *cert_far(q, k))
    covered = {q, 2 * q - 1, 2 * q - 2, 2 * q - 4} | {2 * q + k for k in ks}
    missing = set(D2(q)) - covered
    fails = {k: v for k, v in results.items() if v != "ok"}
    return fails, missing
