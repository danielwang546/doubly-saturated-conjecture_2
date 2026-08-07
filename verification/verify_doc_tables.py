"""Verify the EXACT parametric tables written in conjecture2_proof.md (P3 section),
including completeness of the case split, for all odd q in [15, 101]."""
from conj2_linear import D2


def norm(x, n):
    x %= n
    return min(x, n - x)


def witness(q, g):
    """Return c exactly as specified in the document, or None if no case matches."""
    if 1 <= g <= q - 1:
        if g == (q - 7) // 2:
            return g + 2 * q + 3
        if 1 <= g <= (q - 9) // 2:
            return g + (5 * q - 1) // 2
        if 9 <= g <= q - 1:
            return g + 2 * q - 4
        if g == 5:
            return 2 * q + 3
        if g == 6:
            return -(2 * q - 1)
        if g == 7:
            return 2 * q + 3
        if g == 8:
            return 2 * q + 7
        return None
    if q + 1 <= g <= 2 * q - 5 or g == 2 * q - 3:
        d = g - q
        if d == 1:
            return g + 2 * q - 4
        if d == 2:
            return g + 2 * q - 1
        if d == 4:
            return g + 2 * q - 2
        return q + g
    if g == 2 * q:
        return q
    if g == 2 * q + 1:
        return 3 * q + 1
    if g == 2 * q + 2:
        return 3 * q + 2
    if g == 2 * q + 4:
        return 3 * q + 4
    return None


def main():
    for q in range(15, 102, 2):
        n = 5 * q
        D2s = set(D2(q))
        bad = []
        for g in range(1, (5 * q - 1) // 2 + 1):
            if g in D2s:
                continue
            c = witness(q, g)
            if c is None:
                bad.append((g, "no case"))
            elif not (norm(c, n) in D2s and norm(c - g, n) in D2s):
                bad.append((g, f"c={c} invalid"))
        print(f"q={q}: {'OK' if not bad else bad[:5]}", flush=True)


main()
