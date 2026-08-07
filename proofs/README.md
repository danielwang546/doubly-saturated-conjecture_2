# Proof documents

Complete informal (human-readable) proofs of the two theorems, written to be
checkable line by line; every finite computation they cite is reproducible
from `../verification/`, and both theorems are additionally formalized in
Lean 4 (`../LeanFormalization/`, `../LeanFormalizationS5/`).

* `conjecture2_proof.md` — **Theorem A, odd case** (formerly Conjecture 2 of
  arXiv:2604.21187): for every odd t ≥ 17, the circulant on 5t−10 vertices
  with the stated distance set is doubly saturated R(3,t)-good.
* `even_theorem_proof.md` — **Theorem A, even case**: the same normal-form
  construction works for every even t ≥ 20.
* `s5_even_theorem_proof.md` — **Theorem B**: for every even t ≥ 8, an
  explicit circulant on 11t−29 vertices is doubly saturated R(5,t)-good;
  includes the discussion of why the construction's mechanism (the parity
  shield) fails for odd t (§4).

Reading order for newcomers: the main README first (definitions and results
at a glance), then whichever proof document matches your interest; the two
Theorem A documents are independent of each other, and Theorem B is
independent of both.
