import RequestProject.Defs

/-! # Core foundational lemmas (merged)

Shared cyclic-norm basics for both parities, the adjacency characterization of `G2`, and the
complement-of-an-isomorphism helper used by the deletion-criticality proofs. -/

namespace DoublySaturated

section Basic

/-- The cyclic norm is invariant under negation. -/
theorem cyclicNorm_neg (n : ℕ) [NeZero n] (x : ZMod n) :
    cyclicNorm n (-x) = cyclicNorm n x := by
  unfold cyclicNorm
  rcases eq_or_ne x 0 with h | h
  · subst h; simp
  · rw [ZMod.neg_val' x]
    have hv : ZMod.val x < n := ZMod.val_lt x
    have hpos : 0 < ZMod.val x := by
      rcases Nat.eq_zero_or_pos (ZMod.val x) with h0 | h0
      · exact absurd (by rwa [ZMod.val_eq_zero] at h0) h
      · exact h0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cyclic norm of a natural number cast, when the number is `< 5q`. -/
theorem cyclicNorm_natCast (q : ℕ) [NeZero (nV q)] (m : ℕ) (h : m < nV q) :
    cyclicNorm (nV q) (m : ZMod (nV q)) = min m (nV q - m) := by
  unfold cyclicNorm
  rw [ZMod.val_natCast_of_lt h]

end Basic

variable (q : ℕ) [NeZero (nV q)]

/-- Adjacency in `G2` is symmetric membership of the cyclic norm in `D₂`. -/
theorem G2_adj_iff (x y : ZMod (nV q)) :
    (G2 q).Adj x y ↔ x ≠ y ∧ inD2 q (cyclicNorm (nV q) (x - y)) := by
  unfold G2
  rw [SimpleGraph.fromRel_adj]
  have : cyclicNorm (nV q) (y - x) = cyclicNorm (nV q) (x - y) := by
    rw [show y - x = -(x - y) by ring, cyclicNorm_neg]
  rw [this]
  tauto

/-- Complement of a graph isomorphism. -/
def Iso.compl {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W} (e : H ≃g K) :
    Hᶜ ≃g Kᶜ := by
  refine ⟨e.toEquiv, ?_⟩
  intro a b
  simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, e.map_adj_iff]

end DoublySaturated
