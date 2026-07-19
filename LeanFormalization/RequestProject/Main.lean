import RequestProject.RemoveEdge

/-!
# Main result: double saturation of the normal-form circulant `G2`

`dsat_G2` is the main theorem in `q`-form: for every `Good q` (odd `q ≥ 15`, or even
`q ≥ 18`), the circulant graph `G2 q` on `5q` vertices is a doubly saturated `R(3, q+2)`-good
graph.  `dsat_t` restates it in `t`-form: for every `t ≥ 17` with `t ≠ 18`, there is a doubly
saturated R(3,t)-good graph on `5t - 10` vertices.
-/

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/-- **Main result.**  For every `Good q` (odd `q ≥ 15`, or even `q ≥ 18`), the normal-form
circulant `G2 q` on `5q` vertices — with distance set
`{q} ∪ {2q-4, 2q-2, 2q-1} ∪ {2q+3} ∪ [2q+5, ⌊5q/2⌋]` — is a doubly saturated
`R(3, q+2)`-good graph:

* it is triangle-free (`G2_triangleFree`) and has no independent set of size `q+2`
  (`G2_no_indep`), hence is `R(3, q+2)`-good;
* adding any non-edge creates a triangle (`G2_saturated`); and
* removing any edge creates an independent `(q+2)`-set (`G2_deletion_critical`). -/
theorem dsat_G2 (hgood : Good q) :
    IsDoublySaturatedRST (G2 q) 3 (q + 2) := by
  refine ⟨⟨G2_triangleFree q hgood, G2_no_indep q hgood⟩, ?_, ?_⟩
  · intro u v huv hnadj hRST
    obtain ⟨w, hw1, hw2⟩ := G2_saturated q hgood u v huv hnadj
    have h_clique : (G2 q ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsNClique 3 {u, v, w} := by
      refine ⟨?_, ?_⟩
      · simp_all +decide [SimpleGraph.fromEdgeSet_adj]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp +decide [*]
        · exact hw2.ne
        · exact hw1.ne
    exact hRST.1 _ h_clique
  · intro u v hadj hRST
    exact (G2_deletion_critical q hgood u v hadj) hRST.2

/-- **Main result, `t`-form.**  For every `t ≥ 17` with `t ≠ 18`, there is a doubly saturated
R(3,t)-good graph on `5t - 10` vertices — namely `G2 (t - 2)`. -/
theorem dsat_t (t : ℕ) (ht17 : 17 ≤ t) (hne : t ≠ 18) [NeZero (nV (t - 2))] :
    ∃ G : SimpleGraph (ZMod (nV (t - 2))), IsDoublySaturatedRST G 3 t := by
  have h2 : t - 2 + 2 = t := by omega
  refine ⟨G2 (t - 2), ?_⟩
  have hgood : Good (t - 2) := by
    rcases Nat.even_or_odd t with he | ho
    · obtain ⟨k, hk⟩ := he
      exact Or.inr ⟨⟨k - 1, by omega⟩, by omega⟩
    · obtain ⟨k, hk⟩ := ho
      exact Or.inl ⟨⟨k - 1, by omega⟩, by omega⟩
  have hd := dsat_G2 (t - 2) hgood
  rwa [h2] at hd

#print axioms dsat_G2
#print axioms dsat_t

end DoublySaturated
