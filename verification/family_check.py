"""Verify the doubling family:
Base (Conjecture 2, param q odd): Circ(5q, Dq),
  Dq = {q-2, q-1} u [q+3, (3q-3)/2] u {(3q+1)/2} u {2q}   (t' = q+2)
Cross set: C = {x: |x| <= 2} u {x: 2q+3 <= |x| <= (5q-1)/2}  in Z_{5q}
Double on Z_{5q} x Z_2 ~ Z_{10q}: distances
  even part: 2*(+-Dq), odd part: from C. Claim: DS R(3, 2q+2)-good.
Emits 'n d1 ...' lines for checker; also validates C conditions.
"""
import sys

def base_D(q):
    t = q + 2
    D = {q - 2, q - 1} | set(range(q + 3, (3 * q - 3) // 2 + 1))
    D |= {(3 * q + 1) // 2, 2 * q}
    return sorted(D)

def cross_C(q):
    npr = 5 * q
    C = set()
    for x in range(npr):
        nx = min(x, npr - x)
        if nx <= 2 or (2 * q + 3 <= nx <= (5 * q - 1) // 2):
            C.add(x)
    return C

def double_dist(q):
    npr = 5 * q
    n = 10 * q
    A = set()
    for d in base_D(q):
        A |= {d, npr - d}
    C = cross_C(q)
    ds = set()
    for d in A:
        z = d if d % 2 == 0 else d + npr
        ds.add(min(z % n, (n - z) % n))
    for c in C:
        z = c if c % 2 == 1 else c + npr
        ds.add(min(z % n, (n - z) % n))
    return sorted(ds)

def check_C_conditions(q):
    npr = 5 * q
    A = set()
    for d in base_D(q):
        A |= {d, npr - d}
    C = cross_C(q)
    # symmetric
    assert all((npr - c) % npr in C for c in C), "C not symmetric"
    # (C+C) cap A = empty
    sums = {(a + b) % npr for a in C for b in C}
    assert not (sums & A), f"q={q}: C+C meets A: {sorted(sums & A)[:5]}"
    # coverage: C u (C+A) = Z
    cov = set(C)
    for c in C:
        for a in A:
            cov.add((c + a) % npr)
    missing = set(range(npr)) - cov
    assert not missing, f"q={q}: uncovered {sorted(missing)[:5]}"
    # size
    assert len(C) == q, f"q={q}: |C|={len(C)} != q"
    return True

if __name__ == "__main__":
    qs = [int(x) for x in sys.argv[1:]]
    for q in qs:
        ok = check_C_conditions(q)
        print(f"{10*q} " + " ".join(map(str, double_dist(q))))
        print(f"q={q} C-conditions ok, t={2*q+2}, n={10*q}", file=sys.stderr)
