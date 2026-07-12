import Mathlib

namespace Conjecture2

/-! # Definitions for Conjecture 2 (doubly saturated R(3,t)-good circulant graphs)

Following Przybocki–Mackey–Heule–Subercaseaux (arXiv:2604.21187) and the style of
their Theorem 1 formalization.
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

/-- The distance set of Conjecture 2, expressed with q = t - 2 (q odd, q ≥ 15):
    D = {q-2, q-1} ∪ [q+3, (3q-3)/2] ∪ {(3q+1)/2} ∪ {2q}.
    (In the paper's t-form: [t-4, t-3] ∪ [t+1, (3t-9)/2] ∪ {(3t-5)/2} ∪ {2t-4}.) -/
def inD (d : ℕ) : Prop :=
  d = q - 2 ∨ d = q - 1 ∨ (q + 3 ≤ d ∧ 2 * d ≤ 3 * q - 3) ∨ 2 * d = 3 * q + 1 ∨ d = 2 * q

/-- The multiplier-2 normal form of the distance set:
    D₂ = {q} ∪ {2q-4, 2q-2, 2q-1} ∪ {2q+3} ∪ [2q+5, (5q-1)/2]. -/
def inD2 (d : ℕ) : Prop :=
  d = q ∨ d = 2 * q - 4 ∨ d = 2 * q - 2 ∨ d = 2 * q - 1 ∨ d = 2 * q + 3 ∨
    (2 * q + 5 ≤ d ∧ 2 * d ≤ 5 * q - 1)

instance : DecidablePred (inD q) := fun _ => by unfold inD; infer_instance
instance : DecidablePred (inD2 q) := fun _ => by unfold inD2; infer_instance

variable [NeZero (nV q)]

/-- The Conjecture 2 circulant graph on ℤ/(5q)ℤ. -/
def G : SimpleGraph (ZMod (nV q)) :=
  SimpleGraph.fromRel (fun x y => inD q (cyclicNorm (nV q) (x - y)))

/-- The isomorphic normal-form graph. -/
def G2 : SimpleGraph (ZMod (nV q)) :=
  SimpleGraph.fromRel (fun x y => inD2 q (cyclicNorm (nV q) (x - y)))

end CirculantDefs

end Conjecture2
