import Mathlib

namespace DoublySaturated

/-! # Definitions for the unified doubly saturated R(3,t)-good circulant theorem

Following Przybocki–Mackey–Heule–Subercaseaux (arXiv:2604.21187) and the style of their
Theorem 1 formalization.  This is the merge of the two formerly-parallel developments
`Conjecture2` (odd `q ≥ 15`) and `EvenTheorem` (even `q ≥ 18`) into a single namespace.

The two developments were file-for-file parallel; their definitions were syntactically
identical except for the upper bound in `inD2` (`2*d ≤ 5*q - 1` odd vs `2*d ≤ 5*q` even),
which define the *same* graph for odd `q` since `2*d` is even and `5*q` is odd.  We keep the
single even-style bound `2*d ≤ 5*q` (equivalently `d ≤ ⌊5q/2⌋`), which is correct for both
parities, and dispatch the parity-dependent proofs on the predicate `Good` below.
-/

section RamseyDefs

variable {V : Type*}

/-- A graph G is R(s,t)-good if it has no clique of size s and no independent set of size t. -/
def IsRST (G : SimpleGraph V) (s t : ℕ) : Prop :=
  G.CliqueFree s ∧ Gᶜ.CliqueFree t

/-- G is doubly saturated R(s,t)-good if it is R(s,t)-good, but adding any non-edge or
    removing any edge yields a graph that is not R(s,t)-good. -/
def IsDoublySaturatedRST (G : SimpleGraph V) (s t : ℕ) : Prop :=
  IsRST G s t ∧
  (∀ u v : V, u ≠ v → ¬G.Adj u v →
    ¬IsRST (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) s t) ∧
  (∀ u v : V, G.Adj u v →
    ¬IsRST (G \ SimpleGraph.fromEdgeSet {s(u, v)}) s t)

end RamseyDefs

section CirculantDefs

/-- Cyclic norm: shortest distance to 0 in ℤ/nℤ. -/
def cyclicNorm (n : ℕ) [NeZero n] (x : ZMod n) : ℕ :=
  min (ZMod.val x) (n - ZMod.val x)

variable (q : ℕ)

/-- Number of vertices: n = 5q (with q = t - 2, so n = 5t - 10). -/
abbrev nV : ℕ := 5 * q

/-- The multiplier-2 normal form of the distance set:
    D₂ = {q} ∪ {2q-4, 2q-2, 2q-1} ∪ {2q+3} ∪ [2q+5, ⌊5q/2⌋].
    The interval upper bound `2*d ≤ 5*q` is correct for both parities: for odd `q` it is
    equivalent to `2*d ≤ 5*q - 1` (since `2*d` is even and `5*q` odd). -/
def inD2 (d : ℕ) : Prop :=
  d = q ∨ d = 2 * q - 4 ∨ d = 2 * q - 2 ∨ d = 2 * q - 1 ∨ d = 2 * q + 3 ∨
    (2 * q + 5 ≤ d ∧ 2 * d ≤ 5 * q)

instance : DecidablePred (inD2 q) := fun _ => by unfold inD2; infer_instance

variable [NeZero (nV q)]

/-- The normal-form circulant graph on ℤ/(5q)ℤ. -/
def G2 : SimpleGraph (ZMod (nV q)) :=
  SimpleGraph.fromRel (fun x y => inD2 q (cyclicNorm (nV q) (x - y)))

end CirculantDefs

/-- The admissible parameter range for the unified theorem: `q` odd and `≥ 15`, or `q` even
and `≥ 18`.  (In `t = q + 2` terms: `t ≥ 17`, `t ≠ 18`.)  Every parity-dependent lemma below
takes `Good q` and dispatches to the odd or even argument. -/
def Good (q : ℕ) : Prop := (Odd q ∧ 15 ≤ q) ∨ (Even q ∧ 18 ≤ q)

/-- Every good `q` is `≥ 15`. -/
theorem Good.le15 {q : ℕ} (h : Good q) : 15 ≤ q := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

end DoublySaturated
