# Doubly saturated Ramsey-good graphs

Constructions, proofs, verification code, and Lean formalizations of doubly
saturated $R(s,t)$-good graphs, continuing the program of
[arXiv:2604.21187](https://arxiv.org/abs/2604.21187)
(Przybocki–Mackey–Heule–Subercaseaux). The two main results:

* **Theorem A** — an explicit circulant family showing that doubly saturated
  $R(3,t)$-good graphs exist for **every $t \ge 17$, $t \ne 18$** (with the
  $t = 18$ cell settled separately by exhaustive search).
* **Theorem B** — an explicit circulant family showing
  $\mathsf{DS}(5,t) \le 11t-29$ for **every even $t \ge 8$**.

Both theorems have complete human-readable proofs (`proofs/`), machine
verification by independent implementations (`verification/`, `data/`), and
`sorry`-free Lean 4 formalizations (`LeanFormalization/`,
`LeanFormalizationS5/`).

## Definitions

Fix integers $s, t \ge 3$. A graph is **$R(s,t)$-good** if it contains no
clique $K_s$ and no independent set of size $t$ (so it witnesses a lower
bound for the Ramsey number $R(s,t)$). It is **doubly saturated** if it is
$R(s,t)$-good and additionally *critical in both directions*: adding any
edge creates a $K_s$, and removing any edge creates an independent set of
size $t$ (and the graph is neither complete nor empty).
$\mathsf{DS}(s,t)$ denotes the least number of vertices of such a graph;
whether one exists at all for every $(s,t)$ is Conjecture 1 of the paper.

All constructions here are **circulants**: $\mathrm{Circ}(n, D)$ has vertex
set $\mathbb{Z}_n$ with $x \sim y$ iff the circular distance
$\min(x-y \bmod n,\ y-x \bmod n)$ lies in the *distance set*
$D \subseteq [1, \lfloor n/2 \rfloor]$. A **bicirculant** $(m;\, S_0, S_1, C)$
consists of two circulant blocks on $\mathbb{Z}_m$ (distance sets $S_0$,
$S_1$) joined by cross edges $(0,i) \sim (1,j)$ iff $j - i \in C$.
Equivalently, a bicirculant is exactly a block circulant graph with blocks
of size $2$: ordering the vertices as the $m$ pairs $((0,i), (1,i))$, the
adjacency matrix is a circulant arrangement of $2 \times 2$ blocks, the
block coupling pair $i$ to pair $j$ depending only on $j - i \bmod m$.
Throughout, $q := t - 2$.

## Results at a glance

**$s = 3$.** Together with the small cases ($t \le 16$; see `data/`), the
results below resolve the $s = 3$ case of Conjecture 1 for every $t$ except
$t = 12$ and $t = 14$.

| $t$ | status |
|---|---|
| $3,\ 5$ | classical: $C_5$; $\mathrm{Circ}(13,\{1,5\})$ |
| $4,\ 6$ | no doubly saturated $R(3,t)$-good graph exists (paper) |
| $11,\ 13,\ 15$ | circulant minima $45$, $55$, $65$ — exhaustive searches complete in `data/` |
| other $7 \le t \le 16$ | individual examples known (paper and follow-up searches) |
| $12,\ 14$ | not resolved in this repository |
| $17+$, $t \ne 18$ | **Theorem A**: $\mathsf{DS}(3,t) \le 5t-10$, uniform circulant family |
| $18$ | circulants exist exactly at $n \in \{87, 88, 89, 92, 94\}$; $\mathsf{DS}(3,18) \le 87$; provably none at $5t-10 = 80$ — the unique break in the $5t-10$ pattern |

**$s = 5$.** Every even cell $t \ge 8$ is settled by Theorem B; the odd
branch from $t = 11$ up is the open frontier.

| $t$ | smallest known | graph |
|---|---|---|
| $5$ | $24$ | authors' non-circulant graph; $\mathrm{Paley}(29)$ is the unique circulant class through $n = 29$ |
| $6$ | $38$ | bicirculant $(19;\, \{1,2,3,5,9\},\ \{4,6,7,8,9\},\ \{0,1,2,5,8,10,14\})$ |
| $7$ | $46$ | bicirculant $(23;\, \{2,3,4,6,7\},\ \{1,5,9,11\},\ \{0,6,7,10,13,14,15,17,20,21,22\})$ |
| $8$ | $59$ | family member $q = 6$; exact minimum (exhaustive), unique |
| $9$ | $70$ | $\mathrm{Circ}(70, [1,2,3,5,8,9,13,15,16,23,24,28,30,34,35])$; unique circulant minimum |
| $10$ | $81$ | family member $q = 8$; exact circulant minimum in $[78, 81]$ |
| even $t \ge 12$ | $\le 11t-29$ | **Theorem B** family |
| odd $t \ge 11$ | **open** | the family's mechanism provably fails for odd $t$; see the proof document §4 |

## Theorem A ($s = 3$): all $t \ge 17$, $t \ne 18$

For every $t \ge 17$ with $t \ne 18$, the circulant graph on $5t-10$
vertices with distance set (writing $q := t-2$)
$$D_2(q) \;=\; \{q\} \,\cup\, \{2q-4,\, 2q-2,\, 2q-1\} \,\cup\, \{2q+3\} \,\cup\, [2q+5,\ \lfloor 5q/2 \rfloor]$$
is a doubly saturated $R(3,t)$-good graph. In particular
$\mathsf{DS}(3,t) \le 5t-10$.

The odd case ($t \ge 17$ odd) is the former Conjecture 2 of
arXiv:2604.21187; for odd $q$ the interval bound
$\lfloor 5q/2 \rfloor = (5q-1)/2$ recovers the original formula, whose
$t$-form distance set is
$[t-4, t-3] \cup [t+1, (3t-9)/2] \cup \{(3t-5)/2\} \cup \{2t-4\}$
(isomorphic via the multiplier $2$). The even case ($t \ge 20$ even) uses
the same normal-form formula, with the interval reaching $n/2$ — the graph
is $(t-1)$-regular in both parities. Proofs:
[`proofs/conjecture2_proof.md`](proofs/conjecture2_proof.md) (odd case),
[`proofs/even_theorem_proof.md`](proofs/even_theorem_proof.md) (even case).

**Theorem ($t = 18$).** Doubly saturated $R(3,18)$-good circulants exist on
exactly $n \in \{87, 88, 89, 92, 94\}$ vertices (exhaustive over all
circulants, $n \le 108$), e.g. $\mathrm{Circ}(87, \{1,4,9,11,21,23,31,37\})$,
which is $(t-2)$-regular; hence $\mathsf{DS}(3,18) \le 87$. No circulant on
$5t-10 = 80$ vertices works.

## Theorem B ($s = 5$): all even $t \ge 8$

For every even $t \ge 8$, the circulant graph on $11t - 29$ vertices with
distance set (writing $q := t-2$, $n := 11q-7$)
$$D(q) \;=\; \{q\} \;\cup\; \{\,d \text{ even} : 2q-2 \le d \le 3q-4\,\} \;\cup\; [\,4q-3,\ \tfrac{11q-8}{2}\,]$$
is a doubly saturated $R(5,t)$-good graph. In particular
$\mathsf{DS}(5,t) \le 11t - 29$ for all even $t \ge 8$, with equality at
$t = 8, 10$ (exhaustive search; the $q = 6, 8$ members are exactly the known
extremal graphs).

The mechanism is a *parity shield*: $n = 11q-7$ is odd while every short
distance is even, so no five short gaps can decompose $n$ — see
[`proofs/s5_even_theorem_proof.md`](proofs/s5_even_theorem_proof.md) for the
complete proof ($K_5$-freeness, $\alpha = t-1$ via a window lemma, and the
closed-form saturation witness tables). The family was verified directly for
every even $q \in [6, 52]$ ($n \le 565$) by three independent checkers
before formalization. **Odd $t \ge 11$ is open** — the parity shield
provably fails there, and the even-family frame is exhausted in its natural
variants; see the proof document §4.

## Repository map

```
proofs/               the three complete proof documents (see proofs/README.md)
verification/         every script backing the finite computations in the
                      proofs, with per-script usage notes (verification/README.md)
data/                 exhaustive-search logs and graph6 catalogs of known
                      DS graphs for these (s,t), with format docs (data/README.md)
LeanFormalization/    Lean 4 formalization of Theorem A  (no sorry)
LeanFormalizationS5/  Lean 4 formalization of Theorem B  (no sorry)
```

## Verifying the results

Everything is reproducible on a laptop:

```
pip install python-sat python-igraph        # needed for the SAT-based checks only
cd verification && gcc -O3 -o checker checker.c
python run_verify.py 15 17 19               # Theorem A odd case, q-values
python even_verify.py                       # Theorem A even case, Q = 18..100
```

`verification/README.md` maps each script to the exact claim it checks and
gives full usage. Every major claim is confirmed by at least two independent
implementations; `data/README.md` explains how to recheck any cataloged
graph from its parameters alone.

## Lean formalizations

Both theorems are formalized in Lean 4 / mathlib v4.28.0, namespace
`DoublySaturated`, no `sorry`.

`LeanFormalization/` — Theorem A, both parities uniform via
`Good q := (Odd q ∧ 15 ≤ q) ∨ (Even q ∧ 18 ≤ q)`:

```lean
theorem dsat_G2 (q : ℕ) [NeZero (nV q)] (hgood : Good q) :
    IsDoublySaturatedRST (G2 q) 3 (q + 2)

theorem dsat_t (t : ℕ) (ht17 : 17 ≤ t) (hne : t ≠ 18) [NeZero (nV (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV (t - 2))), IsDoublySaturatedRST G 3 t
```

Axiom profile: the standard three plus `Lean.ofReduceBool` /
`Lean.trustCompiler` (from the `native_decide` Line-Lemma certificate).

`LeanFormalizationS5/` — Theorem B:

```lean
theorem dsat_G5 (q : ℕ) [NeZero (nV5 q)] (hq : Even q) (h6 : 6 ≤ q) :
    IsDoublySaturatedRST (G5 q) 5 (q + 2)

theorem dsat5_t (t : ℕ) (ht : 8 ≤ t) (hev : Even t) [NeZero (nV5 (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV5 (t - 2))), IsDoublySaturatedRST G 5 t
```

Axiom profile: **standard axioms only** (`propext`, `Classical.choice`,
`Quot.sound`) — fully parametric proofs, no kernel-level computation. Layout
and merge notes in `LeanFormalizationS5/README.md`.

## Provenance

Proofs found by Claude (Anthropic), guided by exhaustive search and SAT
experiments; formalized by [Aristotle](https://aristotle.harmonic.fun)
(Harmonic) — Theorem A: projects `69cd6767` + `547bb7a6`/`97a9b3ad`;
Theorem B: three independent successful runs for the goodness half
(`a776615f` primary, `d67154a4`/`15bec8b1` confirming) plus `f0884188`
(maximality) and `01c33086` (minimality); merges and final assembly by
Claude. Searches and builds run by Daniel Wang.

## Related

* The paper: [arXiv:2604.21187](https://arxiv.org/abs/2604.21187)
  (Przybocki–Mackey–Heule–Subercaseaux) — introduces double saturation,
  proves the nonexistence and small cases cited above, and states
  Conjectures 1 and 2.
* The authors' repository:
  [bprzybocki/doubly-saturated](https://github.com/bprzybocki/doubly-saturated)
  — their original checkers and Lean formalization accompanying the paper.
* This repository was previously named `doubly-saturated-conjecture_2`,
  after the paper's Conjecture 2 (the odd-$t$ half of Theorem A), which was
  its original scope.
