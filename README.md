# Doubly saturated Ramsey-good graphs

Constructions, proofs, and Lean formalizations of doubly saturated $R(s,t)$-good
graphs (arXiv:2604.21187, Przybocki–Mackey–Heule–Subercaseaux): the complete
$s = 3$ family theorem ($t \ge 17$, $t \ne 18$) and an infinite family for
$s = 5$, even $t \ge 8$.

*(This repository was previously named `doubly-saturated-conjecture_2`, after the
paper's Conjecture 2 — the odd-$t$ half of the $s=3$ theorem — which was its
original scope.)*

A graph is $R(s,t)$-good if it contains no $K_s$ and no independent set of size
$t$; it is *doubly saturated* if, in addition, adding any edge creates a $K_s$
and removing any edge creates an independent $t$-set. $\mathsf{DS}(s,t)$ denotes
the least order of such a graph.

---

## Theorem A ($s = 3$): all $t \ge 17$, $t \ne 18$

For every $t \ge 17$ with $t \ne 18$, the circulant graph on $5t-10$ vertices
with distance set (writing $q := t-2$)
$$D_2(q) \;=\; \{q\} \,\cup\, \{2q-4,\, 2q-2,\, 2q-1\} \,\cup\, \{2q+3\} \,\cup\, [2q+5,\ \lfloor 5q/2 \rfloor]$$
is a doubly saturated $R(3,t)$-good graph. In particular $\mathsf{DS}(3,t) \le 5t-10$.

**Theorem ($t = 18$).** Doubly saturated $R(3,18)$-good circulants exist on exactly
$n \in \{87, 88, 89, 92, 94\}$ vertices (exhaustive over all circulants, $n \le 108$),
e.g. $\mathrm{Circ}(87, \{1,4,9,11,21,23,31,37\})$, which is $(t-2)$-regular; hence
$\mathsf{DS}(3,18) \le 87$. No circulant on $5t-10 = 80$ vertices works — the unique
break in the $5t-10$ pattern.

The odd case ($t \ge 17$ odd) is the former Conjecture 2 of arXiv:2604.21187; for odd $q$
the interval bound $\lfloor 5q/2 \rfloor = (5q-1)/2$ recovers the original formula, whose
$t$-form distance set is $[t-4, t-3] \cup [t+1, (3t-9)/2] \cup \{(3t-5)/2\} \cup \{2t-4\}$
(isomorphic via the multiplier $2$). The even case ($t \ge 20$ even) uses the same
normal-form formula, with the interval reaching $n/2$ — the graph is $(t-1)$-regular in
both parities.

Together with the small cases ($t \le 16$; see the data section), this resolves the
$s = 3$ case of Conjecture 1 of arXiv:2604.21187 **for every $t$ except $t = 12$ and
$t = 14$**.

## Theorem B ($s = 5$): all even $t \ge 8$

For every even $t \ge 8$, the circulant graph on $11t - 29$ vertices with distance set
(writing $q := t-2$, $n := 11q-7$)
$$D(q) \;=\; \{q\} \;\cup\; \{\,d \text{ even} : 2q-2 \le d \le 3q-4\,\} \;\cup\; [\,4q-3,\ \tfrac{11q-8}{2}\,]$$
is a doubly saturated $R(5,t)$-good graph. In particular
$\mathsf{DS}(5,t) \le 11t - 29$ for all even $t \ge 8$, with equality at $t = 8, 10$
(exhaustive search; the $q = 6, 8$ members are exactly the known extremal graphs).

The mechanism is a parity shield: $n = 11q-7$ is odd while every short distance is
even, so no five short gaps can decompose $n$ — see
[`s5_even_theorem_proof.md`](s5_even_theorem_proof.md) for the complete proof
($K_5$-freeness, $\alpha = t-1$ via a window lemma, and the closed-form saturation
witness tables). The family was verified directly for every even
$q \in [6, 52]$ ($n \le 565$) by three independent checkers before formalization.

Known small $s=5$ cells beyond the family (this project, verified twice
independently): $t=6$ on 38 vertices and $t=7$ on 46 vertices (bicirculants:
two circulant blocks on $\mathbb{Z}_m$ joined by a cross-difference set;
$(m; S_0, S_1, C) = (19; \{1,2,3,5,9\}, \{4,6,7,8,9\}, \{0,1,2,5,8,10,14\})$ and
$(23; \{2,3,4,6,7\}, \{1,5,9,11\}, \{0,6,7,10,13,14,15,17,20,21,22\})$ respectively),
and $t=9$ on 70 vertices, the unique circulant minimum
$\mathrm{Circ}(70, [1,2,3,5,8,9,13,15,16,23,24,28,30,34,35])$; $t = 5$ has the
authors' 24-vertex graph and $\mathrm{Paley}(29)$. **Odd $t \ge 11$ is open** — the
parity shield provably fails there, and the even-family frame is exhausted in its
natural variants; see the proof document §4.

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

Axiom profile: the standard three plus `Lean.ofReduceBool` / `Lean.trustCompiler`
(from the `native_decide` Line-Lemma certificate).

`LeanFormalizationS5/` — Theorem B:

```lean
theorem dsat_G5 (q : ℕ) [NeZero (nV5 q)] (hq : Even q) (h6 : 6 ≤ q) :
    IsDoublySaturatedRST (G5 q) 5 (q + 2)

theorem dsat5_t (t : ℕ) (ht : 8 ≤ t) (hev : Even t) [NeZero (nV5 (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV5 (t - 2))), IsDoublySaturatedRST G 5 t
```

Axiom profile: **standard axioms only** (`propext`, `Classical.choice`,
`Quot.sound`) — fully parametric proofs, no kernel-level computation. Layout and
merge notes in `LeanFormalizationS5/README.md`.

Provenance: proofs found by Claude (Anthropic), guided by exhaustive search and
SAT experiments; formalized by [Aristotle](https://aristotle.harmonic.fun)
(Harmonic) — Theorem A: projects `69cd6767` + `547bb7a6`/`97a9b3ad`; Theorem B:
three independent successful runs for the goodness half (`a776615f` primary,
`d67154a4`/`15bec8b1` confirming) plus `f0884188` (maximality) and `01c33086`
(minimality); merges and final assembly by Claude.

## Verification scripts

Requires `pip install python-sat python-igraph`; `checker.c` builds with `gcc -O3`.

Theorem A, odd case: `run_verify.py`, `verify_all.py`, `verify_doc_tables.py`,
`line_lemma_cert.py`, `chain_model.py`, `conj2_check.py`. Even case:
`even_verify.py` (every proof ingredient for even $q \in [18, 100]$),
`family_check.py` (the parity-doubling discovery route), `checker.c` (exact
bitset checker, end-to-end for even $q \in [18, 152]$ and the sweeps below).

## Computational results (`data/`)

* `circulant_t11.log` — exhaustive, $t=11$: solutions exactly at $n = 45$
  ($n \le 49$ complete).
* `circulant_t13.log` — exhaustive, $t=13$: solutions exactly at $n = 55$
  ($n \le 67$ complete).
* `circulant_t15.log` — exhaustive, $t=15$: solutions exactly at
  $n \in \{65, 66, 69, 71\}$ ($n \le 87$ complete). With $t = 11, 13$, this
  completes the odd side of $s=3$: **every odd $t \ge 3$ admits a doubly
  saturated $R(3,t)$-good graph.**
* `circulant_t18.log` — exhaustive, $t=18$: solutions exactly at
  $n \in \{87, 88, 89, 92, 94\}$ ($n \le 108$).

* `r5_hits.{g6,index.txt}` — all 118 known doubly saturated $R(5,t)$-good
  circulant classes, $t = 5..10$ (one graph6 line per multiplier class, with
  parameters, degrees, and $\alpha/\omega$ in the index), from the exhaustive
  and grammar sweeps behind Theorem B; includes the $t=9$ population at
  $n = 70..90$ and the $t=8,10$ extremal graphs.
* `r5_blockcirc_hits.{g6,index.txt}` — the doubly saturated $R(5,6)$ and
  $R(5,7)$ bicirculant classes (complete windowed classification at
  $n = 38/40/42$, and the $t=7$ classes incl. the $n=46$ minimum).

Status of the remaining $s=3$ cases of Conjecture 1:
* $t = 12, 14$: provably **no circulant** doubly saturated graph exists
  (exhaustive over all admissible orders). Existence of non-circulant examples
  is open. A complete SAT encoding for two-copy doubling over the 191 maximal
  Ramsey$(3,7)$-graphs on 22 vertices ($t=12$) ran inconclusively; the $t=14$
  analog awaits larger compute.
* $t = 16$: a sporadic doubly saturated $R(3,16)$-good circulant exists on
  $70 = 5t-10$ vertices, $\mathrm{Circ}(70, \{5,15,16,24,25,28,34,35\})$ — the
  parity double of the unique 35-vertex $R(3,9)$ graph ($t = 4, 6$: none exist;
  $t = 8, 10$: non-circulant examples exist [arXiv:2604.21187]).
