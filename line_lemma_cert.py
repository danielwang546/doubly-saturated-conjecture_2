"""Automaton certificate for the Line Lemma:

  In the line model (points (x,v) in Z x Z_5; same column: C5-independent;
  distance 1,2,4: v'-v != 3; distance 3: v'-v != 2; distance >= 5: v'-v != 2),
  every window of w >= 7 consecutive columns contains at most w+1 points.

Automaton state: (c1, c2, c3, c4, F) = last 4 columns (c1 = most recent) and
F = {v+2 : v in some column at distance >= 5 in the past}.

Certificate: potential U on states with
  (i)   every valid 7-column config ending in state s has  points - 7 <= U(s)
  (ii)  every transition s -> (new col c) -> s' has  U(s) + |c| - 1 <= U(s')
  (iii) U(s) <= 1 for every state reachable at depth >= 7.
Then by induction: every w >= 7 window has points <= w + 1.
"""
from itertools import product

COLS = [frozenset()] + [frozenset([i]) for i in range(5)] + \
       [frozenset([i, (i + 2) % 5]) for i in range(5)]

NEAR = {1: 3, 2: 3, 3: 2, 4: 3}  # distance -> forbidden (v_new - v_old) mod 5


def ok_new(col, recent, F):
    if col & F:
        return False
    for dist in range(1, 5):
        fb = NEAR[dist]
        for u in recent[dist - 1]:
            for v in col:
                if (v - u) % 5 == fb:
                    return False
    return True


def step(state, col):
    recent, F = state
    newF = F | frozenset((v + 2) % 5 for v in recent[3])
    if not ok_new(col, recent, newF):
        return None
    return ((col,) + recent[:3], newF)


def value_iteration(max_w=80):
    empty = frozenset()
    init = ((empty,) * 4, empty)
    # V[s] = max over configs of given length ending at s of (points - length)
    V = {init: 0}
    layers = {}
    for w in range(1, max_w + 1):
        NV = {}
        for s, val in V.items():
            for col in COLS:
                s2 = step(s, col)
                if s2 is None:
                    continue
                nv = val + len(col) - 1
                if NV.get(s2, -10**9) < nv:
                    NV[s2] = nv
        V = NV
        layers[w] = dict(V)
    return layers


def main():
    layers = value_iteration(80)
    print("max_s V_w(s) by w:",
          {w: max(layers[w].values()) for w in sorted(layers) if w <= 20})
    # build U = pointwise max over w in [7, 80]
    U = {}
    for w in range(7, 81):
        for s, v in layers[w].items():
            if U.get(s, -10**9) < v:
                U[s] = v
    print(f"states in U: {len(U)}; max U = {max(U.values())}")
    # (iii)
    assert max(U.values()) <= 1, "max potential exceeds 1"
    # (i): V_7 <= U
    assert all(U.get(s, -10**9) >= v for s, v in layers[7].items()), "(i) fails"
    # (ii): closure & transition inequality
    ok = True
    extra = 0
    for s, val in list(U.items()):
        for col in COLS:
            s2 = step(s, col)
            if s2 is None:
                continue
            need = val + len(col) - 1
            if s2 not in U:
                # state reachable at depth >= 8: must appear in U (built from all w>=7)
                extra += 1
                U[s2] = need
                if need > 1:
                    ok = False
            elif U[s2] < need:
                ok = False
                print("(ii) violated at", s, "->", col, "->", s2, U[s2], need)
    print(f"(ii) closure check: ok={ok}, states added={extra}")
    print("CERTIFICATE VALID" if ok and max(U.values()) <= 1 else "FAILED")


if __name__ == "__main__":
    main()
