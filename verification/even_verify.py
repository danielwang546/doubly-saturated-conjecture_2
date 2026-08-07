"""Parametric verification for the EVEN-Q analog of Conjecture 2.
G_Q = Circ(5Q, D2(Q)), D2(Q) = {Q} u {2Q-4,2Q-2,2Q-1} u {2Q+3} u [2Q+5, 5Q/2],
Q even >= 18, t = Q+2.
Checks, for each Q:
 1. f-table: pentagon-decomposition adjacency rule (identical to odd case)
 2. P1: A sum-free
 3. P3: parametric maximality witnesses
 4. P4: deletion templates A/B/C (verbatim odd templates, k extended to Q/2),
    each having exactly one violating pair = the deleted edge.
"""
import sys

def build(Q):
    n = 5 * Q
    D2 = {Q, 2 * Q - 4, 2 * Q - 2, 2 * Q - 1, 2 * Q + 3} | \
         set(range(2 * Q + 5, 5 * Q // 2 + 1))
    A = set()
    for d in D2:
        A |= {d % n, (n - d) % n}
    return n, D2, A

def norm(x, n):
    x %= n
    return min(x, n - x)

def f_rule(delta, Q):
    if delta in (1, 2, 4):
        return 3
    if delta == 3 or 5 <= delta <= Q - 5 or delta == Q - 3:
        return 2
    if delta in (Q - 4, Q - 2, Q - 1):
        return 1
    raise ValueError(delta)

def check_f_table(Q, n, A):
    for delta in range(1, Q):
        for c in range(5):
            diff = (delta + c * Q) % n
            adj = diff in A
            expected = (c % 5 == f_rule(delta, Q)) or \
                       ((-c) % 5 == f_rule(Q - delta, Q) if False else False)
            # rule: (a,i),(b,j), a<b, adjacent iff j-i = f(b-a) mod 5
            # difference (b + jQ) - (a + iQ) = delta + cQ with c = j-i
            expected = (c == f_rule(delta, Q))
            if adj != expected:
                return False, (delta, c)
    # in-chain: distance Q adjacent, 2Q not
    if norm(Q, n) not in A or norm(2 * Q, n) in A:
        return False, "chain"
    return True, None

def check_sumfree(Q, n, A):
    for a in A:
        for b in A:
            if (a + b) % n in A:
                return False, (a, b)
    return True, None

def p3_witness(g, Q):
    """Return common neighbour c for non-edge {0,g}, or None."""
    n = 5 * Q
    H = 5 * Q // 2  # = n/2
    # low range
    if 1 <= g <= Q - 1:
        if g <= Q // 2 - 5:
            return g + H          # c-g = H in D2; |c| = H-g in [2Q+5, H-1]
        if 9 <= g:
            return g + (2 * Q - 4)
        # leftover g in {5,6,7,8}, only when Q/2-5 < g <= 8 (Q <= 24)
        if g == 5:
            return 2 * Q + 3      # c-g = 2Q-2
        if g == 6:
            return -(2 * Q - 1)   # c-g = -(2Q+5)
        if g == 7:
            return 2 * Q + 3      # c-g = 2Q-4
        if g == 8:
            return 2 * Q + 7      # c-g = 2Q-1
        return None
    # mid range g = Q + d
    if Q + 1 <= g <= 2 * Q - 5 or g == 2 * Q - 3:
        d = g - Q
        if d not in (1, 2, 4):
            return 2 * Q + d
        if d == 1:
            return g + (2 * Q - 4)
        if d == 2:
            return g + (2 * Q - 1)
        if d == 4:
            return g + (2 * Q - 2)
    if g == 2 * Q:
        return Q
    if g == 2 * Q + 1:
        return 3 * Q + 1
    if g == 2 * Q + 2:
        return 3 * Q + 2
    if g == 2 * Q + 4:
        return 3 * Q + 4
    return None

def check_p3(Q, n, D2, A):
    for g in range(1, n // 2 + 1):
        if g in D2:
            continue
        c = p3_witness(g, Q)
        if c is None:
            return False, (g, "no witness")
        if norm(c, n) not in D2 or norm(c - g, n) not in D2:
            return False, (g, c)
    return True, None

def chain_set(assign, Q):
    """assign: dict chain x -> set of indices. Return vertex set."""
    S = set()
    for x, idxs in assign.items():
        for i in idxs:
            S.add((x % Q) + (i % 5) * Q)
    return S

def violating_pairs(S, n, A):
    S = sorted(S)
    bad = []
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            if (S[j] - S[i]) % n in A:
                bad.append((S[i], S[j]))
    return bad

def template_A(Q):
    a = {0: {0, 1, 3}, 1: {0}, 2: {0}, 4: {0}, 3: {4}}
    for x in range(5, Q - 4):
        a[x] = {4}
    a[Q - 4] = {3}; a[Q - 3] = {4}; a[Q - 2] = {3}; a[Q - 1] = {3}
    return a

def template_B(Q, e):
    a = {0: {0, 2}, (Q - e): {4, 1}}
    for x in (1, 2, 4):
        a.setdefault(x, {1})
    if e == 1:
        a.setdefault(3, {1})
    for x in range(Q):
        a.setdefault(x, {0})
    return a

def template_C(Q, k):
    a = {0: {0, 2}, k: {0, 2}}
    for x in list(range(1, k)) + list(range(k + 1, Q - 4)):
        a[x] = {1}
    for x in range(Q - 4, Q):
        a[x] = {0}
    return a

def check_p4(Q, n, D2, A):
    cases = [("A", Q, template_A(Q))]
    for e in (1, 2, 4):
        cases.append((f"B{e}", 2 * Q - e, template_B(Q, e)))
    ks = [3] + list(range(5, Q // 2 + 1))
    for k in ks:
        cases.append((f"C{k}", 2 * Q + k, template_C(Q, k)))
    # coverage of D2
    covered = {d for _, d, _ in cases}
    if covered != D2:
        return False, ("coverage", covered ^ D2)
    for name, d2, assign in cases:
        S = chain_set(assign, Q)
        if len(S) != Q + 2:
            return False, (name, "size", len(S))
        if 0 not in S or d2 % n not in S:
            return False, (name, "endpoints")
        bad = violating_pairs(S, n, A)
        if bad != [(0, d2 % n)] and bad != [(min(0, d2), max(0, d2))]:
            if len(bad) != 1 or set(bad[0]) != {0, d2 % n}:
                return False, (name, "violations", bad[:3])
    return True, None

def verify(Q):
    n, D2, A = build(Q)
    for label, fn in [("f-table", check_f_table), ("sumfree", check_sumfree)]:
        ok, info = fn(Q, n, A)
        if not ok:
            return f"Q={Q} FAIL {label}: {info}"
    ok, info = check_p3(Q, n, D2, A)
    if not ok:
        return f"Q={Q} FAIL P3: {info}"
    ok, info = check_p4(Q, n, D2, A)
    if not ok:
        return f"Q={Q} FAIL P4: {info}"
    return f"Q={Q} OK (t={Q+2}, n={n})"

if __name__ == "__main__":
    qs = [int(x) for x in sys.argv[1:]] or list(range(18, 102, 2))
    for Q in qs:
        print(verify(Q), flush=True)
