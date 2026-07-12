import RequestProject.Saturation

namespace Conjecture2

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

/-! ### Explicit deletion witnesses per template (see PROVIDED SOLUTION above). -/

set_option maxHeartbeats 8000000 in
/-- Template A (`d = q`). -/
theorem deletion_A (hq15 : 15 ≤ q) (hodd : q % 2 = 1)
    (d : ZMod (nV q)) (hdv : d.val = q) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  refine not_cliqueFree_of_indep_nat q d 0 q
    (insert 0 (insert q (insert (3*q) (insert 1 (insert 2 (insert 4 (insert (3+4*q)
      (insert (4*q-4) (insert (5*q-3) (insert (4*q-2) (insert (4*q-1)
      (Finset.Ico (4*q+5) (5*q-4))))))))))))) ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((q : ℕ) : ZMod (nV q)) = ((d.val : ℕ) : ZMod (nV q)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_Ico] at hn; omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega)]
    rw [Nat.card_Ico]; omega
  · intro a ha b hb hab hadj
    simp only [Finset.mem_insert, Finset.mem_Ico] at ha hb
    unfold inD2 at hadj
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb <;>
      omega

set_option maxHeartbeats 8000000 in
/-- Template B, `e = 4` (`d = 2q-4`). -/
theorem deletion_B4 (hq15 : 15 ≤ q) (hodd : q % 2 = 1)
    (d : ZMod (nV q)) (hdv : d.val = 2*q-4) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  refine not_cliqueFree_of_indep_nat q d 0 (2*q-4)
    (insert 0 (insert (2*q) (insert (5*q-4) (insert (2*q-4) (insert (q+1) (insert (q+2)
      (insert (q+4) (insert 3 (Finset.Ico 5 (q-4) ∪ Finset.Ico (q-3) q))))))))) ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((2*q-4 : ℕ) : ZMod (nV q)) = ((d.val : ℕ) : ZMod (nV q)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hn; omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega)]
    rw [Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_left]; intro x hx hx2;
          simp only [Finset.mem_Ico] at hx hx2; omega)]
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  · intro a ha b hb hab hadj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at ha hb
    unfold inD2 at hadj
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb <;>
      omega

set_option maxHeartbeats 8000000 in
/-- Template B, `e = 2` (`d = 2q-2`). -/
theorem deletion_B2 (hq15 : 15 ≤ q) (hodd : q % 2 = 1)
    (d : ZMod (nV q)) (hdv : d.val = 2*q-2) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  refine not_cliqueFree_of_indep_nat q d 0 (2*q-2)
    (insert 0 (insert (2*q) (insert (5*q-2) (insert (2*q-2) (insert (q+1) (insert (q+2)
      (insert (q+4) (insert 3 (Finset.Ico 5 (q-2) ∪ Finset.Ico (q-1) q))))))))) ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((2*q-2 : ℕ) : ZMod (nV q)) = ((d.val : ℕ) : ZMod (nV q)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hn; omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega)]
    rw [Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_left]; intro x hx hx2;
          simp only [Finset.mem_Ico] at hx hx2; omega)]
    rw [Nat.card_Ico, Nat.card_Ico]; omega
  · intro a ha b hb hab hadj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at ha hb
    unfold inD2 at hadj
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb <;>
      omega

set_option maxHeartbeats 8000000 in
/-- Template B, `e = 1` (`d = 2q-1`). -/
theorem deletion_B1 (hq15 : 15 ≤ q) (hodd : q % 2 = 1)
    (d : ZMod (nV q)) (hdv : d.val = 2*q-1) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  refine not_cliqueFree_of_indep_nat q d 0 (2*q-1)
    (insert 0 (insert (2*q) (insert (5*q-1) (insert (2*q-1) (insert (q+1) (insert (q+2)
      (insert (q+3) (insert (q+4) (Finset.Ico 5 (q-1)))))))))) ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((2*q-1 : ℕ) : ZMod (nV q)) = ((d.val : ℕ) : ZMod (nV q)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_Ico] at hn; omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega)]
    rw [Nat.card_Ico]; omega
  · intro a ha b hb hab hadj
    simp only [Finset.mem_insert, Finset.mem_Ico] at ha hb
    unfold inD2 at hadj
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb <;>
      omega

set_option maxHeartbeats 8000000 in
/-- Template C (`d = 2q+k`, `k = 3` or `5 ≤ k ≤ (q-1)/2`, `(q,k) ≠ (15,7)`). -/
theorem deletion_C (hq15 : 15 ≤ q) (hodd : q % 2 = 1) (k : ℕ)
    (hk : k = 3 ∨ (5 ≤ k ∧ 2*k ≤ q-1)) (hexc : ¬(q = 15 ∧ k = 7))
    (d : ZMod (nV q)) (hdv : d.val = 2*q+k) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  refine not_cliqueFree_of_indep_nat q d 0 (2*q+k)
    (insert 0 (insert (2*q) (insert k (insert (2*q+k)
      (Finset.Ico (q+1) (q+k) ∪ Finset.Ico (q+k+1) (2*q-4) ∪ Finset.Ico (q-4) q)))))
    ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((2*q+k : ℕ) : ZMod (nV q)) = ((d.val : ℕ) : ZMod (nV q)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hn; omega
  · repeat rw [Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega)]
    rw [Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_left]; intro x hx hx2;
          simp only [Finset.mem_union, Finset.mem_Ico] at hx hx2; omega)]
    rw [Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_left]; intro x hx hx2;
          simp only [Finset.mem_Ico] at hx hx2; omega)]
    rw [Nat.card_Ico, Nat.card_Ico, Nat.card_Ico]; omega
  · intro a ha b hb hab hadj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at ha hb
    unfold inD2 at hadj
    rcases ha with rfl | rfl | rfl | rfl | ha <;>
      rcases hb with rfl | rfl | rfl | rfl | hb <;>
      omega

/-- Exceptional case `(q,k) = (15,7)`, i.e. `q = 15`, `d = 37`. -/
theorem deletion_exc (d : ZMod (nV 15)) (hdv : d.val = 37) :
    ¬((G2 15 \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (15 + 2)) := by
  haveI : NeZero (nV 15) := ⟨by norm_num [nV]⟩
  refine not_cliqueFree_of_indep_nat 15 d 0 37
    ({0, 45, 61, 62, 48, 64, 50, 51, 37, 67, 68, 69, 55, 56, 57, 58, 44} : Finset ℕ)
    ?_ ?_ ?_ ?_ ?_
  · simp
  · have h1 : ((37 : ℕ) : ZMod (nV 15)) = ((d.val : ℕ) : ZMod (nV 15)) := by rw [hdv]
    rw [h1, ZMod.natCast_zmod_val]
  · decide
  · decide
  · decide

/-- Core deletion-criticality for representatives with norm `= d.val`. -/
theorem deletion_critical_val (hq : Odd q) (hq15 : 15 ≤ q) (d : ZMod (nV q)) (hd0 : d ≠ 0)
    (hval : 2 * d.val ≤ 5 * q) (hdd2 : inD2 q d.val) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  have hodd : q % 2 = 1 := by rcases hq with ⟨k,hk⟩; omega
  rcases hdd2 with h | h | h | h | h | ⟨h1, h2⟩
  · exact deletion_A q hq15 hodd d h
  · exact deletion_B4 q hq15 hodd d h
  · exact deletion_B2 q hq15 hodd d h
  · exact deletion_B1 q hq15 hodd d h
  · exact deletion_C q hq15 hodd 3 (Or.inl rfl) (by omega) d (by omega)
  · set k := d.val - 2*q with hkdef
    have hval2 : d.val = 2*q + k := by omega
    by_cases hqk : q = 15 ∧ k = 7
    · obtain ⟨hq15', hk7⟩ := hqk
      subst hq15'
      exact deletion_exc d (by omega)
    · exact deletion_C q hq15 hodd k (Or.inr ⟨by omega, by omega⟩) hqk d hval2

/-- Core deletion-criticality: removing the edge `{0, d}` (for `d ∈ D₂`) leaves an
independent set of size `q+2`. -/
theorem deletion_critical_zero (hq : Odd q) (hq15 : 15 ≤ q) (d : ZMod (nV q)) (hd0 : d ≠ 0)
    (hdd : inD2 q (cyclicNorm (nV q) d)) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  have hdvpos : 0 < d.val := ZMod.val_pos.mpr hd0
  by_cases hval : 2 * d.val ≤ 5 * q
  · apply deletion_critical_val q hq hq15 d hd0 hval
    have hnorm : cyclicNorm (nV q) d = d.val := by
      unfold cyclicNorm; rw [min_eq_left (by simp only [nV]; omega)]
    rwa [hnorm] at hdd
  · apply deletion_critical_neg_reduce q d
    have hnegval : (-d).val = 5*q - d.val := by
      rw [ZMod.neg_val']
      have hlt : (nV q - d.val) < nV q := by simp only [nV]; omega
      simp only [nV] at hlt ⊢; rw [Nat.mod_eq_of_lt hlt]
    apply deletion_critical_val q hq hq15 (-d) (neg_ne_zero.mpr hd0) (by omega)
    have hnormneg : cyclicNorm (nV q) (-d) = (-d).val := by
      unfold cyclicNorm; rw [min_eq_left (by simp only [nV]; omega)]
    rw [cyclicNorm_neg] at hnormneg
    rw [← hnormneg]; exact hdd

theorem G2_deletion_critical (hq : Odd q) (hq15 : 15 ≤ q) :
    ∀ u v : ZMod (nV q), (G2 q).Adj u v →
      ¬((G2 q \ SimpleGraph.fromEdgeSet {s(u, v)})ᶜ.CliqueFree (q + 2)) := by
  intro u v hadj
  have hne : u ≠ v := hadj.ne
  have hd0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdd : inD2 q (cyclicNorm (nV q) (v - u)) := by
    rw [G2_adj_iff] at hadj
    rw [show v - u = -(u - v) by ring, cyclicNorm_neg]; exact hadj.2
  let τ : G2 q ≃g G2 q :=
    ⟨Equiv.addRight u, fun {x y} => by simpa using G2_adj_add_right q x y u⟩
  have hτ0 : τ 0 = u := by simp [τ]
  have hτd : τ (v - u) = v := by simp only [τ, RelIso.coe_fn_mk, Equiv.coe_addRight]; ring
  have e := sdiff_edge_iso τ 0 (v - u)
  rw [hτ0, hτd] at e
  intro hcf
  exact deletion_critical_zero q hq hq15 (v - u) hd0 hdd
    (hcf.comap (Iso.compl e).toEmbedding)

end Conjecture2
