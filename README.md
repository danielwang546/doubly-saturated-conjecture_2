# Doubly saturated $R(3,t)$-good graphs for all $t \ge 17$, $t \ne 18$

**Theorem.** For every $t \ge 17$ with $t \ne 18$, the circulant graph on $5t-10$ vertices
with distance set (writing $q := t-2$)
$$D_2(q) \;=\; \{q\} \,\cup\, \{2q-4,\, 2q-2,\, 2q-1\} \,\cup\, \{2q+3\} \,\cup\, [2q+5,\ \lfloor 5q/2 \rfloor]$$
is a doubly saturated $R(3,t)$-good graph. In particular $\mathsf{DS}(3,t) \le 5t-10$ for
all such $t$.

**Theorem (t = 18).** Doubly saturated $R(3,18)$-good circulants exist on exactly
$n \in \{87, 88, 89, 92, 94\}$ vertices (exhaustive over all circulants, $n \le 108$),
e.g. $\mathrm{Circ}(87, \{1,4,9,11,21,23,31,37\})$, which is $(t-2)$-regular; hence
$\mathsf{DS}(3,18) \le 87$. No circulant on $5t-10 = 80$ vertices works — the unique
break in the $5t-10$ pattern.

The odd case ($t \ge 17$ odd) is the former Conjecture 2 of arXiv:2604.21187; for odd $q$
the interval bound $\lfloor 5q/2 \rfloor = (5q-1)/2$ recovers the original formula, whose
$t$-form distance set is $[t-4, t-3] \cup [t+1, (3t-9)/2] \cup \{(3t-5)/2\} \cup \{2t-4\}$
(isomorphic via the multiplier $2$). The even case ($t \ge 20$ even) is new: the same
normal-form formula, with the interval reaching $n/2$, whose distance class contributes
one neighbour per vertex — so the graph is $(t-1)$-regular in both parities.

Together with the small cases ($t \le 16$; see below), this resolves the $s = 3$ case of
Conjecture 1 of arXiv:2604.21187 **for every $t$ except $t = 12$ and $t = 14$**.

## Proofs

* [`conjecture2_proof.md`](conjecture2_proof.md) — complete informal proof, odd case.
* [`even_theorem_proof.md`](even_theorem_proof.md) — complete informal proof, even case.

The proofs share their architecture, and the heart is common: the pentagon-decomposition
offset table $f(\delta)$, the twisted-unrolling identity
$f(\delta) + f(q-\delta) \equiv -1 \pmod 5$, the Line Lemma (a 17,167-state automaton
certificate), and the seam-averaging step are *identical in both parities*. Parity enters
only in the maximality witness table and the deletion-template boundary: template C
requires $k \le q - 9$ with $k \le \lfloor q/2 \rfloor$, which for even $q$ forces
$q \ge 18$ — precisely explaining the failure at $t = 18$.

## Lean formalization

`LeanFormalization/` contains a fully merged development (namespace `DoublySaturated`,
mathlib v4.28.0, no `sorry`), with both parities handled uniformly through the predicate
`Good q := (Odd q ∧ 15 ≤ q) ∨ (Even q ∧ 18 ≤ q)`:

```lean
theorem dsat_G2 (q : ℕ) [NeZero (nV q)] (hgood : Good q) :
    IsDoublySaturatedRST (G2 q) 3 (q + 2)

theorem dsat_t (t : ℕ) (ht17 : 17 ≤ t) (hne : t ≠ 18) [NeZero (nV (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV (t - 2))), IsDoublySaturatedRST G 3 t
```

Axiom profile: the standard three plus `Lean.ofReduceBool` / `Lean.trustCompiler`, from
the `native_decide` check of the Line Lemma automaton certificate
(`RequestProject/LineAuto.lean`) — same caveat as the original odd-case formalization.
The deletion argument is split across `Deletion1/2/3.lean` to reduce build memory.

Provenance: odd case formalized by [Aristotle](https://aristotle.harmonic.fun) (Harmonic)
from a proof found by Claude (Anthropic); even case likewise (Aristotle projects
`69cd6767` + `547bb7a6`/`97a9b3ad` for the final arithmetic lemma, two independent
fills); the merged single-namespace development was produced by Claude Opus and builds
cleanly. Note the merged development states everything in the normal form `G2`; the
original-form odd statement (`G`, distance set $D$, multiplier-2 isomorphism) is
available in the repository history.

## Verification scripts

Requires `pip install python-sat python-igraph`; `checker.c` builds with `gcc -O3`.

Odd case (as before): `run_verify.py`, `verify_all.py`, `verify_doc_tables.py`,
`line_lemma_cert.py`, `chain_model.py`, `conj2_check.py`.

Even case and beyond:
* `even_verify.py` — for every even $q \in [18, 100]$: the $f$-table against the literal
  adjacency, sum-freeness (P1), every maximality witness (P3), every deletion template
  (P4) including uniqueness of the violating pair and the $D_2$-coverage of the case
  split.
* `family_check.py` — the parity-doubling construction and cross-set conditions (the
  discovery route: the even graphs for $q \equiv 2 \bmod 4$ are two copies of odd-case
  graphs joined by a cross difference set).
* `checker.c` — exact bitset checker (independence bound + deletion-criticality) used
  for end-to-end confirmation for all even $q \in [18, 152]$ and for the exhaustive
  sweeps below.

## Computational results (`data/`)

* `circulant_t11.log` — exhaustive sweep, $t = 11$: doubly saturated $R(3,11)$-good
  circulants exist exactly at $n = 45$ (6 distance sets), $n \le 49$ (complete since
  $R(3,11) \le 50$).
* `circulant_t13.log` — exhaustive sweep, $t = 13$: doubly saturated $R(3,13)$-good
  circulants exist exactly at $n = 55$ (24 distance sets), $n \le 67$ (complete since
  $R(3,13) \le 68$).
* `circulant_t15.log` — exhaustive sweep, $t = 15$: solutions exactly at
  $n \in \{65, 66, 69, 71\}$ ($n \le 87$, complete since $R(3,15) \le 88$). Together with
  $t = 11, 13$ above, this completes the odd side: **every odd $t \ge 3$ admits a doubly
  saturated $R(3,t)$-good graph.**
* `circulant_t18.log` — exhaustive sweep, $t = 18$: doubly saturated $R(3,18)$-good
  circulants exist exactly at $n \in \{87, 88, 89, 92, 94\}$ (28/40/22/44/23 distance
  sets; 1/2/1/2/1 classes up to multiplier equivalence), $n \le 108$.

Status of the two remaining cases of Conjecture 1 for $s = 3$:
* $t = 12, 14$: provably **no circulant** doubly saturated graph exists (exhaustive over
  all admissible orders). Existence of non-circulant examples is open. A complete SAT
  encoding for two-copy doubling over the 191 maximal Ramsey$(3,7)$-graphs on 22 vertices
  ($t=12$) ran inconclusively (all bases stalled in CEGAR after ~$10^3$ learned clauses
  each; no SAT or UNSAT verdicts); the $t=14$ analog over the 477,142 maximal
  Ramsey$(3,8)$-graphs on 27 vertices passes its witness prescreen in full and awaits
  larger compute.
* $t = 16$: a sporadic doubly saturated $R(3,16)$-good circulant exists on $70 = 5t-10$
  vertices, $\mathrm{Circ}(70, \{5,15,16,24,25,28,34,35\})$ — the parity double of the
  unique 35-vertex $R(3,9)$ graph ($t = 4, 6$: none exist; $t = 8, 10$: non-circulant
  examples exist [arXiv:2604.21187]; formula fails at $q = 14, 16$).
