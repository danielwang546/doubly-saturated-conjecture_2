import RequestProject.Deletion3

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/-- Core deletion-criticality for representatives with norm `= d.val`. -/
theorem deletion_critical_val (hgood : Good q) (d : ZMod (nV q)) (hd0 : d ≠ 0)
    (hval : 2 * d.val ≤ 5 * q) (hdd2 : inD2 q d.val) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  have hq15 : 15 ≤ q := hgood.le15
  rcases hdd2 with h | h | h | h | h | ⟨h1, h2⟩
  · exact deletion_A q hgood d h
  · exact deletion_B4 q hgood d h
  · exact deletion_B2 q hgood d h
  · exact deletion_B1 q hgood d h
  · exact deletion_C q hgood 3 (Or.inl rfl) (by omega) d (by omega)
  · set k := d.val - 2*q with hkdef
    have hval2 : d.val = 2*q + k := by omega
    by_cases hqk : q = 15 ∧ k = 7
    · obtain ⟨hq15', hk7⟩ := hqk
      subst hq15'
      exact deletion_exc d (by omega)
    · exact deletion_C q hgood k (Or.inr ⟨by omega, by omega⟩) hqk d hval2

/-- Core deletion-criticality: removing the edge `{0, d}` (for `d ∈ D₂`) leaves an
independent set of size `q+2`. -/
theorem deletion_critical_zero (hgood : Good q) (d : ZMod (nV q)) (hd0 : d ≠ 0)
    (hdd : inD2 q (cyclicNorm (nV q) d)) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  have hq15 : 15 ≤ q := hgood.le15
  have hdlt : d.val < 5 * q := by have := ZMod.val_lt d; simpa [nV] using this
  have hdvpos : 0 < d.val := ZMod.val_pos.mpr hd0
  by_cases hval : 2 * d.val ≤ 5 * q
  · apply deletion_critical_val q hgood d hd0 hval
    have hnorm : cyclicNorm (nV q) d = d.val := by
      unfold cyclicNorm; rw [min_eq_left (by simp only [nV]; omega)]
    rwa [hnorm] at hdd
  · apply deletion_critical_neg_reduce q d
    have hnegval : (-d).val = 5*q - d.val := by
      rw [ZMod.neg_val']
      have hlt : (nV q - d.val) < nV q := by simp only [nV]; omega
      simp only [nV] at hlt ⊢; rw [Nat.mod_eq_of_lt hlt]
    apply deletion_critical_val q hgood (-d) (neg_ne_zero.mpr hd0) (by omega)
    have hnormneg : cyclicNorm (nV q) (-d) = (-d).val := by
      unfold cyclicNorm; rw [min_eq_left (by simp only [nV]; omega)]
    rw [cyclicNorm_neg] at hnormneg
    rw [← hnormneg]; exact hdd

/-- **Deletion-criticality.**  Removing any edge of `G2 q` leaves an independent `(q+2)`-set. -/
theorem G2_deletion_critical (hgood : Good q) :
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
  exact deletion_critical_zero q hgood (v - u) hd0 hdd
    (hcf.comap (Iso.compl e).toEmbedding)

end DoublySaturated
