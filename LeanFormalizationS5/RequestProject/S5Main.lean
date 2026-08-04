import RequestProject.S5Goodness
import RequestProject.S5Saturation
import RequestProject.S5Removal

/-!
# Main result: the s = 5 even-t doubly saturated family

`dsat_G5`: for every even q ≥ 6, the circulant `G5 q` on 11q − 7 vertices
with distance set {q} ∪ {evens 2q−2..3q−4} ∪ [4q−3, (11q−8)/2] is a doubly
saturated R(5, q+2)-good graph.  `dsat5_t` restates it in t-form: for every
even t ≥ 8 there is a doubly saturated R(5,t)-good graph on 11t − 29
vertices.  Assembly mirrors the s = 3 `dsat_G2` proof: goodness is
`G5_isRST`; a non-edge plus its witness triangle from `G5_saturated` forms a
5-clique in the augmented graph; `G5_deletion_critical` is literally the
required non-goodness of the deleted graph.
-/

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV5 q)]

/-- **Main theorem (q-form).**  For every even q ≥ 6 the family circulant is
doubly saturated R(5, q+2)-good. -/
theorem dsat_G5 (hq : Even q) (h6 : 6 ≤ q) :
    IsDoublySaturatedRST (G5 q) 5 (q + 2) := by
  refine ⟨G5_isRST q hq h6, ?_, ?_⟩
  · intro u v huv hnadj hRST
    obtain ⟨w1, w2, w3, h12, h13, h23, hu1, hu2, hu3, hv1, hv2, hv3⟩ :=
      G5_saturated q hq h6 u v huv hnadj
    have h_clique :
        (G5 q ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsNClique 5
          {u, v, w1, w2, w3} := by
      refine ⟨?_, ?_⟩
      · simp_all +decide [SimpleGraph.fromEdgeSet_adj]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp +decide [*]
        · exact h23.ne
        · exact ⟨h12.ne, h13.ne⟩
        · exact ⟨hv1.ne, hv2.ne, hv3.ne⟩
        · exact ⟨hu1.ne, hu2.ne, hu3.ne⟩
    exact hRST.1 _ h_clique
  · intro u v hadj hRST
    exact (G5_deletion_critical q hq h6 u v hadj) hRST.2

/-- **Main theorem (t-form).**  For every even t ≥ 8 there is a doubly
saturated R(5,t)-good graph on 11t − 29 vertices, namely `G5 (t − 2)`. -/
theorem dsat5_t (t : ℕ) (ht : 8 ≤ t) (hev : Even t) [NeZero (nV5 (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV5 (t - 2))), IsDoublySaturatedRST G 5 t := by
  have h2 : t - 2 + 2 = t := by omega
  refine ⟨G5 (t - 2), ?_⟩
  have hq : Even (t - 2) := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  have hd := dsat_G5 (t - 2) hq (by omega)
  rwa [h2] at hd

#print axioms dsat_G5
#print axioms dsat5_t

end DoublySaturated
