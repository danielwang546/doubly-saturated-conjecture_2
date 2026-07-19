# Lean formalization: doubly saturated R(3,t)-good circulants, t ≥ 17, t ≠ 18

A Lean 4 development (mathlib v4.28.0, namespace `DoublySaturated`, no `sorry`) of the
main theorem of this repository, covering both parities uniformly through the predicate
`Good q := (Odd q ∧ 15 ≤ q) ∨ (Even q ∧ 18 ≤ q)`:

```lean
-- q-form
theorem dsat_G2 (q : ℕ) [NeZero (nV q)] (hgood : Good q) :
    IsDoublySaturatedRST (G2 q) 3 (q + 2)

-- t-form
theorem dsat_t (t : ℕ) (ht17 : 17 ≤ t) (hne : t ≠ 18) [NeZero (nV (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV (t - 2))), IsDoublySaturatedRST G 3 t
```

For every `Good q` — i.e. odd `q ≥ 15` or even `q ≥ 18`, equivalently `t = q + 2 ≥ 17`,
`t ≠ 18` — the normal-form circulant `G2 q` on `5q = 5t - 10` vertices is a doubly
saturated R(3,t)-good graph. Distance set:
`D₂(q) = {q} ∪ {2q-4, 2q-2, 2q-1} ∪ {2q+3} ∪ [2q+5, ⌊5q/2⌋]`, encoded with the
parity-uniform interval bound `2*d ≤ 5*q` (for odd `q` this is equivalent to
`2*d ≤ 5*q - 1`, since `2*d` is even and `5*q` is odd). Most lemmas are proved directly
from `Good q`; the genuinely parity-specific parts (`no_triangle_nat`,
`offset_nat_core`, `within_nat`, `saturated_nat`, and the deletion templates) dispatch
on the two cases of `Good`.

For `t = 18` no circulant on `5t−10 = 80` vertices exists; doubly saturated
R(3,18)-good circulants do exist on `n ∈ {87, 88, 89, 92, 94}`, e.g.
`Circ(87, {1,4,9,11,21,23,31,37})` (computational certificate; not formalized here).

## Module layout

```
RequestProject/
  Defs.lean         definitions: IsRST, IsDoublySaturatedRST, cyclicNorm, inD2, G2, Good
  Core.lean         cyclic-norm basics, G2 adjacency, complement-of-iso helper
  LineAuto.lean     the q-independent line model + native_decide certificates (namespace LineModel)
  LineModel.lean    the Line Lemma / Cyclic Lemma (namespace LineModel)
  TriangleFree.lean P1: G2 is triangle-free
  IndepBound.lean   P2: α(G2) ≤ q+1  (reduces to LineModel.cyclic_lemma)
  Saturation.lean   P3: every non-edge has a common neighbour
  EdgeInfra.lean  ┐
  Deletion1.lean  │ P4: deletion-criticality — explicit independent-set templates,
  Deletion2.lean  │ split across files (chained by imports) to bound peak build memory
  Deletion3.lean  │
  RemoveEdge.lean ┘
  Main.lean         assembly: dsat_G2, dsat_t
```

## Axiom profile

`#print axioms dsat_G2` reports the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) together with `Lean.ofReduceBool` and `Lean.trustCompiler`: the Line
Lemma's 17,167-state automaton certificate (`LineAuto`) is checked by `native_decide`,
which trusts Lean's compiler in addition to its kernel.

## Provenance

The informal proofs (odd case: formerly Conjecture 2 of arXiv:2604.21187; even case:
its even-parameter analog) were found by Claude (Anthropic), guided by SAT experiments.
The formalization was produced by Aristotle (Harmonic); the two parity cases were
consolidated into the present uniform development by Claude (Anthropic).

Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>