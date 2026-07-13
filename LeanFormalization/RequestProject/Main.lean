import RequestProject.RemoveEdge

namespace Conjecture2

variable (q : ℕ) [NeZero (nV q)]

/-- `IsRST` transfers along a graph isomorphism. -/
theorem isRST_of_iso {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W} {s t : ℕ}
    (e : H ≃g K) (h : IsRST K s t) : IsRST H s t :=
  ⟨h.1.comap e.toEmbedding, h.2.comap (Iso.compl e).toEmbedding⟩

/-
Double saturation transfers along a graph isomorphism.
-/
theorem IsDoublySaturatedRST_of_iso {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    {s t : ℕ} (e : H ≃g K) (h : IsDoublySaturatedRST K s t) :
    IsDoublySaturatedRST H s t := by
  constructor;
  · exact isRST_of_iso e h.1;
  · constructor;
    · intro u v huv huv';
      have h_iso : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) ≃g (K ⊔ SimpleGraph.fromEdgeSet {s(e u, e v)}) := by
        refine' { Equiv.trans e.toEquiv ( Equiv.refl W ) with .. } ; simp +decide [ SimpleGraph.fromEdgeSet_adj ];
        simp +decide [ e.map_adj_iff ];
      have := h.2.1 ( e u ) ( e v ) ?_ ?_;
      · exact fun h => this <| isRST_of_iso h_iso.symm h;
      · exact e.injective.ne huv;
      · exact fun h => huv' <| e.map_adj_iff.mp h;
    · intro u v huv;
      have h_iso : (H \ SimpleGraph.fromEdgeSet {s(u, v)}) ≃g (K \ SimpleGraph.fromEdgeSet {s(e u, e v)}) := by
        refine' { Equiv.trans e.toEquiv ( Equiv.refl _ ) with .. };
        simp +decide [ SimpleGraph.sdiff_adj, e.map_adj_iff ];
      exact fun h' => h.2.2 ( e u ) ( e v ) ( by simpa using e.map_adj_iff.2 huv ) ( isRST_of_iso h_iso.symm h' )

/-
Double saturation of the normal-form graph `G2`.
-/
theorem dsat_G2 (hq : Odd q) (hq15 : 15 ≤ q) :
    IsDoublySaturatedRST (G2 q) 3 (q + 2) := by
  refine ⟨⟨G2_triangleFree q hq hq15, G2_no_indep q hq hq15⟩, ?_, ?_⟩
  · intro u v huv hnadj hRST
    obtain ⟨w, hw1, hw2⟩ := G2_saturated q hq hq15 u v huv hnadj
    have h_clique : (G2 q ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsNClique 3 {u, v, w} := by
      refine' ⟨ _, _ ⟩;
      · simp_all +decide [ SimpleGraph.fromEdgeSet_adj ];
      · rw [ Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton ] <;> simp +decide [ * ];
        · exact hw2.ne;
        · exact hw1.ne;
    exact hRST.1 _ h_clique
  · intro u v hadj hRST
    exact (G2_deletion_critical q hq hq15 u v hadj) hRST.2

/-
PROVIDED SOLUTION (assembly). G2 is triangle-free (Lemma 1) and has no independent set
of size q+2 = t (Lemma 2), hence is R(3,t)-good. Adding any non-edge creates a triangle
(Lemma 3), so the result is not R(3,t)-good; removing any edge creates an independent
(q+2)-set (Lemma 4), likewise. Transfer through the isomorphism of Lemma 0.
-/
theorem conjecture2 (t : ℕ) (ht : Odd t) (ht17 : 17 ≤ t) [NeZero (nV (t - 2))] :
    IsDoublySaturatedRST (G (t - 2)) 3 t := by
  obtain ⟨q, rfl⟩ : ∃ q, t = q + 2 := ⟨t - 2, by omega⟩
  have hq : Odd q := by
    rcases ht with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hq15 : 15 ≤ q := by omega
  have hne : NeZero (nV q) := by
    have : nV (q + 2 - 2) = nV q := by norm_num
    rwa [this] at ‹NeZero (nV (q + 2 - 2))›
  show IsDoublySaturatedRST (G q) 3 (q + 2)
  obtain ⟨e⟩ := iso_G_G2 q hq hq15
  exact IsDoublySaturatedRST_of_iso e (dsat_G2 q hq hq15)


#print axioms conjecture2

end Conjecture2
