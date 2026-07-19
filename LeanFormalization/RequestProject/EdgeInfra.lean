import RequestProject.Saturation

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/-- Translation invariance of `G2` adjacency. -/
theorem G2_adj_add_right (x y c : ZMod (nV q)) :
    (G2 q).Adj (x + c) (y + c) ↔ (G2 q).Adj x y := by
  rw [G2_adj_iff, G2_adj_iff, show (x + c) - (y + c) = x - y by ring]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨fun h => h1 (by rw [h]), h2⟩
  · exact ⟨fun h => h1 (add_right_cancel h), h2⟩

/-- A graph isomorphism transports edge-deletions. -/
def sdiff_edge_iso {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (e : H ≃g K) (a b : V) :
    (H \ SimpleGraph.fromEdgeSet {s(a, b)}) ≃g
      (K \ SimpleGraph.fromEdgeSet {s(e a, e b)}) := by
  refine ⟨e.toEquiv, ?_⟩
  intro x y
  simp only [SimpleGraph.sdiff_adj, RelIso.coe_fn_toEquiv, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, e.map_adj_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have key : (s(e x, e y) = s(e a, e b)) ↔ (s(x, y) = s(a, b)) := by
    rw [Sym2.eq_iff, Sym2.eq_iff]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  rw [key]

/-! ### Infrastructure for the explicit deletion witnesses.

We represent independent sets as `Finset ℕ` of residue representatives `< 5q`, cast into
`ZMod (5q)`.  Adjacency of two representatives reduces to a cyclic-norm membership in `D₂`
which is a pure arithmetic condition (`inD2`), and hence amenable to `omega`. -/

/-- Cyclic norm of a difference of natural-number casts (both `< 5q`) equals the cyclic
distance between the representatives. -/
theorem cyclicNorm_sub_natCast (a b : ℕ) (ha : a < 5*q) (hb : b < 5*q) :
    cyclicNorm (nV q) ((a : ZMod (nV q)) - (b : ZMod (nV q)))
      = min (max a b - min a b) (5*q - (max a b - min a b)) := by
  rcases le_total b a with h | h
  · have hab : (a : ZMod (nV q)) - (b : ZMod (nV q)) = ((a - b : ℕ) : ZMod (nV q)) := by
      push_cast [Nat.cast_sub h]; ring
    rw [hab, cyclicNorm_natCast q (a-b) (by simp only [nV]; omega)]
    rw [max_eq_left h, min_eq_right h]
  · have hab : (a : ZMod (nV q)) - (b : ZMod (nV q)) = -(((b - a : ℕ) : ZMod (nV q))) := by
      push_cast [Nat.cast_sub h]; ring
    rw [hab, cyclicNorm_neg, cyclicNorm_natCast q (b-a) (by simp only [nV]; omega)]
    rw [max_eq_right h, min_eq_left h]

-- The natural-number cast into `ZMod (5q)` is injective on representatives `< 5q`.
omit [NeZero (nV q)] in
theorem natCast_inj_lt (a b : ℕ) (ha : a < 5*q) (hb : b < 5*q)
    (h : (a : ZMod (nV q)) = (b : ZMod (nV q))) : a = b := by
  haveI : NeZero (nV q) := ⟨by simp only [nV]; omega⟩
  have := ZMod.val_natCast_of_lt (n := nV q) (a := a) (by simpa [nV] using ha)
  have := ZMod.val_natCast_of_lt (n := nV q) (a := b) (by simpa [nV] using hb)
  rw [h] at *; omega

/-- Bridge: a finset `S` of size `q+2` whose only `G2`-adjacent pair is `{0,d}` witnesses
that the edge-deleted graph is not `(q+2)`-independence-free. -/
theorem not_cliqueFree_of_indep (d : ZMod (nV q))
    (S : Finset (ZMod (nV q))) (hcard : S.card = q + 2)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, (G2 q).Adj a b → s(a,b) = s(0,d)) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  intro hcf
  apply hcf S
  refine ⟨?_, hcard⟩
  intro a ha b hb hab
  rw [SimpleGraph.compl_adj]
  refine ⟨hab, ?_⟩
  rw [SimpleGraph.sdiff_adj]
  rintro ⟨hadj, hne⟩
  apply hne
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨hpair a ha b hb hadj, hab⟩

/-- Natural-number version of the bridge: `A : Finset ℕ` of representatives `< 5q`, with
`a0, b0` the representatives of the endpoints `0, d`, whose only cyclically-adjacent pair is
`{a0,b0}`. -/
theorem not_cliqueFree_of_indep_nat (d : ZMod (nV q)) (a0 b0 : ℕ) (A : Finset ℕ)
    (hca0 : (a0 : ZMod (nV q)) = 0) (hcb0 : (b0 : ZMod (nV q)) = d)
    (hA : ∀ n ∈ A, n < 5*q)
    (hcard : A.card = q + 2)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      inD2 q (min (max a b - min a b) (5*q - (max a b - min a b))) →
      (a = a0 ∧ b = b0) ∨ (a = b0 ∧ b = a0)) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  set f : ℕ → ZMod (nV q) := fun n => (n : ZMod (nV q)) with hf
  set S : Finset (ZMod (nV q)) := A.image f with hS
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    exact natCast_inj_lt q x y (hA x hx) (hA y hy) hxy
  have hScard : S.card = q + 2 := by
    rw [hS, Finset.card_image_of_injOn hinj, hcard]
  apply not_cliqueFree_of_indep q d S hScard
  intro a ha b hb hadj
  rw [hS, Finset.mem_image] at ha hb
  obtain ⟨na, hna, rfl⟩ := ha
  obtain ⟨nb, hnb, rfl⟩ := hb
  rw [hf] at hadj ⊢
  simp only at hadj ⊢
  rw [G2_adj_iff, cyclicNorm_sub_natCast q na nb (hA na hna) (hA nb hnb)] at hadj
  have hne : na ≠ nb := by
    intro h; apply hadj.1; rw [h]
  rcases hpair na hna nb hnb hne hadj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; rw [hca0, hcb0]
  · subst h1; subst h2; rw [hca0, hcb0]; exact Sym2.eq_swap

/-- Negation is an automorphism of `G2`. -/
theorem G2_adj_neg (x y : ZMod (nV q)) : (G2 q).Adj (-x) (-y) ↔ (G2 q).Adj x y := by
  rw [G2_adj_iff, G2_adj_iff, show (-x) - (-y) = -(x-y) by ring, cyclicNorm_neg]
  constructor <;> rintro ⟨h1,h2⟩
  · exact ⟨fun h => h1 (by rw [h]), h2⟩
  · exact ⟨fun h => h1 (neg_injective h), h2⟩

/-- Negation symmetry: it suffices to construct the witness for `{0, -d}`. -/
theorem deletion_critical_neg_reduce (d : ZMod (nV q))
    (h : ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, -d)})ᶜ.CliqueFree (q + 2))) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  let ν : G2 q ≃g G2 q :=
    ⟨Equiv.neg (ZMod (nV q)), fun {x y} => by simpa using G2_adj_neg q x y⟩
  have hν0 : ν 0 = 0 := by simp [ν]
  have hνd : ν d = -d := by simp [ν]
  have e := sdiff_edge_iso ν 0 d
  rw [hν0, hνd] at e
  intro hcf
  exact h (hcf.comap (Iso.compl e.symm).toEmbedding)
end DoublySaturated
