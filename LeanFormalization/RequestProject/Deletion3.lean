import RequestProject.Deletion2

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

set_option maxHeartbeats 8000000 in
/-- Template C (`d = 2q+k`, `k = 3` or `5 ≤ k ≤ ⌊q/2⌋`, `(q,k) ≠ (15,7)`). -/
theorem deletion_C (hgood : Good q) (k : ℕ)
    (hk : k = 3 ∨ (5 ≤ k ∧ 2*k ≤ q)) (hexc : ¬(q = 15 ∧ k = 7))
    (d : ZMod (nV q)) (hdv : d.val = 2*q+k) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · have hodd : q % 2 = 1 := by rcases hq with ⟨k, hk⟩; omega
    have hk' : k = 3 ∨ (5 ≤ k ∧ 2*k ≤ q-1) := by
      rcases hk with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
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
  · have heven : q % 2 = 0 := by rcases hq with ⟨k, hk⟩; omega
    apply not_cliqueFree_of_indep_nat q d 0 (2 * q + k);
    any_goals exact ({0, 2 * q, k, 2 * q + k} ∪ Finset.Ico (q + 1) (q + k) ∪ Finset.Ico (q - 4) q ∪ Finset.Ico (q + k + 1) (2 * q - 4));
    · norm_num;
    · rw [ ← ZMod.natCast_zmod_val d, hdv ];
    · simp +zetaDelta at *;
      grind;
    · rw [ Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint ];
      · rcases hk with ( rfl | ⟨ hk₁, hk₂ ⟩ ) <;> simp +arith +decide [ Finset.card_range ] at *; all_goals grind;
      · rcases hk with ( rfl | ⟨ hk₁, hk₂ ⟩ ) <;> simp +arith +decide [ Finset.disjoint_left ];
        · exact ⟨ fun _ => by linarith, fun _ => by linarith ⟩;
        · lia;
      · simp +decide [ Finset.disjoint_left ];
        grind;
      · simp +decide [ Finset.disjoint_left ];
        grind;
    · intro a ha b hb hab h;
      contrapose! h;
      unfold inD2; simp +decide [ * ] ;
      simp +zetaDelta at *;
      rcases hk with ( rfl | ⟨ hk₁, hk₂ ⟩ ); all_goals omega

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

end DoublySaturated
