import RequestProject.Deletion1

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

set_option maxHeartbeats 8000000 in
theorem deletion_B2 (hgood : Good q) (d : ZMod (nV q)) (hdv : d.val = 2*q-2) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · have hodd : q % 2 = 1 := by rcases hq with ⟨k, hk⟩; omega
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
  · have heven : q % 2 = 0 := by rcases hq with ⟨k, hk⟩; omega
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
theorem deletion_B1 (hgood : Good q) (d : ZMod (nV q)) (hdv : d.val = 2*q-1) :
    ¬((G2 q \ SimpleGraph.fromEdgeSet {s(0, d)})ᶜ.CliqueFree (q + 2)) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · have hodd : q % 2 = 1 := by rcases hq with ⟨k, hk⟩; omega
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
  · have heven : q % 2 = 0 := by rcases hq with ⟨k, hk⟩; omega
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

end DoublySaturated
