"""Chain model for the alpha bound of Conjecture 2 (D2 picture).

Vertices of Circ(5q, D2) = pairs (x, i), x in [0,q), i in Z_5  <->  x + i*q.
Independent set <-> assignment S_x subset Z_5 with:
  - each S_x independent in C5 (no two elements differing by ±1 mod 5)
  - for a < b, delta = b - a:  (S_b - S_a) mod 5 avoids f(delta)
      f = 3 if delta in {1,2,4}
      f = 2 if delta in {3} u [5, q-5] u {q-3}
      f = 1 if delta in {q-4, q-2, q-1}
Claim: max total = q+1.
"""
import sys
from itertools import product
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Cadical195
from conj2_linear import D2


def f_rule(delta, q):
    if delta in (1, 2, 4):
        return 3
    if delta == 3 or 5 <= delta <= q - 5 or delta == q - 3:
        return 2
    if delta in (q - 4, q - 2, q - 1):
        return 1
    raise ValueError(delta)


def verify_rules(q):
    """check f matches actual adjacency in Circ(5q, D2)"""
    n = 5 * q
    D2set = set(D2(q))
    ok = True
    for delta in range(1, q):
        for c in range(5):
            d = (delta + c * q) % n
            adj = min(d, n - d) in D2set
            want = (c == f_rule(delta, q))
            if adj != want:
                ok = False
                print(f"  MISMATCH q={q} delta={delta} c={c} adj={adj}")
    # within chain: c=1,4 adjacent; c=2,3 not
    for c in range(1, 5):
        d = c * q % n
        adj = min(d, n - d) in D2set
        if adj != (c in (1, 4)):
            ok = False
            print(f"  chain-internal mismatch c={c}")
    return ok


def var(x, i, q):
    return x * 5 + i + 1


def chain_sat(q, bound, extra=None, forbid_empty=False, forbid=None):
    cnf = CNF()
    for x in range(q):
        for i in range(5):
            cnf.append([-var(x, i, q), -var(x, (i + 1) % 5, q)])
    for a in range(q):
        for b in range(a + 1, q):
            fr = f_rule(b - a, q)
            for i in range(5):
                cnf.append([-var(a, i, q), -var(b, (i + fr) % 5, q)])
    if forbid_empty:
        for x in range(q):
            cnf.append([var(x, i, q) for i in range(5)])
    if forbid:
        for cl in forbid:
            cnf.append(cl)
    lits = [var(x, i, q) for x in range(q) for i in range(5)]
    card = CardEnc.atleast(lits=lits, bound=bound, top_id=5 * q,
                           encoding=EncType.mtotalizer)
    cnf.extend(card.clauses)
    with Cadical195(bootstrap_with=cnf) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
        return {x: sorted(i for i in range(5) if var(x, i, q) in m)
                for x in range(q)}


def profile(sol, q):
    d = sum(1 for x in sol if len(sol[x]) == 2)
    s1 = sum(1 for x in sol if len(sol[x]) == 1)
    e = sum(1 for x in sol if len(sol[x]) == 0)
    return d, s1, e


if __name__ == "__main__":
    for q in [int(x) for x in sys.argv[1:]]:
        print(f"q={q}: rules_ok={verify_rules(q)}")
        sol = chain_sat(q, q + 1)
        print(f"  total q+1 achievable: {sol is not None}")
        if sol:
            d, s1, e = profile(sol, q)
            print(f"  example: d={d} s={s1} e={e}: " +
                  " ".join(f"{x}:{''.join(map(str, sol[x]))}" for x in range(q) if sol[x]))
        print(f"  total q+2 achievable: {chain_sat(q, q + 2) is not None}")
        print(f"  q+1 with all chains nonempty: {chain_sat(q, q + 1, forbid_empty=True) is not None}")
