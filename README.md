# A proof and formal verification of Conjecture 2

**Theorem (formerly Conjecture 2 of arXiv:2604.21187).** For every odd $t \ge 17$, the
circulant graph on $5t-10$ vertices with distance set
$[t-4, t-3] \cup [t+1, (3t-9)/2] \cup \{(3t-5)/2\} \cup \{2t-4\}$
is a doubly saturated $R(3,t)$-good graph.

In particular $\mathsf{DS}(3,t) \le 5t - 10$ for all odd $t \ge 17$, giving a second
infinite family of doubly saturated Ramsey-good graphs alongside Theorem 1.

The complete informal proof is in [`conjecture2_proof.md`](conjecture2_proof.md). In brief:
multiplying by 2 puts the distance set in a normal form $D_2$; triangle-freeness and
maximality become interval arithmetic over $\pm D_2$; the independence bound
$\alpha \le t-1$ follows from a decomposition of the vertex set into $q = t-2$ pentagons,
a uniform "line model" obtained by a twisted unrolling, a Line Lemma proved by a finite
automaton certificate, and a pigeonhole averaging step; deletion-criticality is witnessed
by four explicit certificate templates.

The proof was found by Claude (Anthropic), guided by SAT experiments, and formalized in
Lean 4 by [Aristotle](https://aristotle.harmonic.fun) (Harmonic); `LeanFormalization/`
proves

```lean
theorem conjecture2 (t : ℕ) (ht : Odd t) (ht17 : 17 ≤ t) [NeZero (nV (t - 2))] :
    IsDoublySaturatedRST (G (t - 2)) 3 t
```

with `IsDoublySaturatedRST` and the circulant graph `G` defined as in the Theorem 1
formalization of this repository. One caveat: unlike the Theorem 1 formalization, the
axiom profile includes `Lean.ofReduceBool` and `Lean.trustCompiler` in addition to the
standard three, because the Line Lemma's automaton certificate is checked by
`native_decide` (`RequestProject/LineAuto.lean`), which trusts Lean's compiler as well as
its kernel.

## Python cross-checks

Requires `pip install python-sat`.

* `run_verify.py` — for every odd $q = t-2 \in [15, 101]$: the multiplier-2 isomorphism,
  triangle-freeness, the full maximality witness table, and all deletion certificates
  (checking the *unique* violating pair is the deleted edge).
* `verify_doc_tables.py` — the parametric witness tables exactly as written in the proof.
* `line_lemma_cert.py` — rebuilds the line-model automaton and validates the certificate
  (17,167 states, max potential 1, transition inequality, base width 7).
* `chain_model.py` — the pentagon offset-rule table against the literal adjacency of
  $\mathrm{Circ}(5q, D_2)$.
* `conj2_check.py` — independent end-to-end SAT verification of double saturation for
  small $t$ (pure PySAT; no external solver binaries needed).

## Files

| File | Role |
| --- | --- |
| `conjecture2_proof.md` | Complete informal proof |
| `LeanFormalization/` | Lean 4 formalization (mathlib v4.28.0) |
| `verify_all.py`, `run_verify.py` | Construction checks for all odd $q \in [15, 101]$ |
| `verify_doc_tables.py` | Witness tables as written in the proof |
| `line_lemma_cert.py` | Automaton certificate for the Line Lemma |
| `chain_model.py` | Pentagon offset-rule table |
| `conj2_check.py`, `conj2_linear.py` | End-to-end SAT check; $D_2$ helpers |
