import Mathlib

namespace DoublySaturated

/-! # Definitions: the s = 5 even-t doubly saturated family

Following the conventions of the existing `DoublySaturated` development
(arXiv:2604.21187 and the s = 3 formalization): `IsRST`, `IsDoublySaturatedRST`
and `cyclicNorm` are verbatim from there, so this file can be merged into that
repository or stand alone.

The family (q even, q ≥ 6, t = q + 2):

    n(q) = 11q − 7,   h = ⌊n/2⌋ = (11q − 8)/2,
    D(q) = {q} ∪ {even d : 2q−2 ≤ d ≤ 3q−4} ∪ [4q−3, h].

`Circ(n(q), D(q))` is doubly saturated R(5, q+2)-good.  Machine-verified for
every even q in [6, 50] by three independent checkers; this development is the
parametric proof for all even q ≥ 6.
-/

section RamseyDefs

variable {V : Type*}

/-- A graph G is R(s,t)-good if it has no clique of size s and no independent
set of size t. -/
def IsRST (G : SimpleGraph V) (s t : ℕ) : Prop :=
  G.CliqueFree s ∧ Gᶜ.CliqueFree t

/-- G is doubly saturated R(s,t)-good if it is R(s,t)-good, but adding any
non-edge or removing any edge yields a graph that is not R(s,t)-good. -/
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

/-- Number of vertices: n = 11q − 7 (with q = t − 2, so n = 11t − 29). -/
abbrev nV5 : ℕ := 11 * q - 7

/-- The distance set of the family:
    D(q) = {q} ∪ {even d : 2q−2 ≤ d ≤ 3q−4} ∪ [4q−3, (11q−8)/2].
    The top-interval upper bound `d ≤ (11q−8)/2` is written `2*d ≤ 11*q - 8`;
    for even q this is exactly `d ≤ ⌊n/2⌋` since n = 11q−7 is odd. -/
def inD5 (d : ℕ) : Prop :=
  d = q ∨ (Even d ∧ 2 * q - 2 ≤ d ∧ d ≤ 3 * q - 4) ∨
    (4 * q - 3 ≤ d ∧ 2 * d ≤ 11 * q - 8)

instance : DecidablePred (inD5 q) := fun _ => by unfold inD5; infer_instance

variable [NeZero (nV5 q)]

/-- The family circulant graph on ℤ/(11q−7)ℤ. -/
def G5 : SimpleGraph (ZMod (nV5 q)) :=
  SimpleGraph.fromRel (fun x y => inD5 q (cyclicNorm (nV5 q) (x - y)))

end CirculantDefs

end DoublySaturated
