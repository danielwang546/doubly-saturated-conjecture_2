import RequestProject.IndepBound

namespace Conjecture2

variable (q : ℕ) [NeZero (nV q)]

/-
PROVIDED SOLUTION (Lemma 3, maximality). By vertex-transitivity consider the non-edge
{0, g}, g ∈ [1, (5q-1)/2] \ D₂. A common neighbour c (with ‖c‖, ‖c-g‖ ∈ D₂) is:
  g ∈ [1, (q-9)/2]                : c = g + (5q-1)/2   (then ‖c‖ = (5q+1)/2 - g)
  g = (q-7)/2                     : c = (5q-1)/2
  g ∈ [9, q-1]                    : c = g + 2q - 4
  g = 5 : c = 2q+3;  g = 6 : c = -(2q-1);  g = 7 : c = 2q+3;  g = 8 : c = 2q+7
      (these four are needed only when q ≤ 21; they are valid for all q ≥ 15)
  g = q + d, d ∈ [1,q-5] ∪ {q-3}, d ∉ {1,2,4} : c = q + g
  g = q+1 : c = 3q-3;   g = q+2 : c = 3q+1;   g = q+4 : c = 3q+2
  g = 2q : c = q;   g = 2q+1 : c = 3q+1;   g = 2q+2 : c = 3q+2;   g = 2q+4 : c = 3q+4.
Each case is a direct membership check in D₂ (details in conjecture2_proof.md §3).
-/
/-- The cyclic norm of `0` is `0`. -/
theorem cyclicNorm_zero : cyclicNorm (nV q) (0 : ZMod (nV q)) = 0 := by
  simp [cyclicNorm]

/- `0 ∉ D₂` for `q ≥ 15`. -/
omit [NeZero (nV q)] in
theorem not_inD2_zero (hq15 : 15 ≤ q) : ¬ inD2 q 0 := by
  simp only [inD2]; omega

/-- The residue value of `c - h` for a natural cast `c` and nonzero `h`. -/
theorem val_natCast_sub (c : ℕ) (hc : c < 5 * q) (h : ZMod (nV q)) (hh : h ≠ 0) :
    ((c : ZMod (nV q)) - h).val = (c + (5 * q - h.val)) % (5 * q) := by
  have hhpos : 0 < h.val := ZMod.val_pos.mpr hh
  have hhlt : h.val < 5 * q := by have := ZMod.val_lt h; simpa [nV] using this
  have hneg : (-h).val = 5 * q - h.val := by
    rw [ZMod.neg_val']
    have hlt : (nV q - h.val) < nV q := by simp only [nV]; omega
    simp only [nV] at hlt ⊢
    rw [Nat.mod_eq_of_lt hlt]
  have hcv : (c : ZMod (nV q)).val = c := by
    rw [ZMod.val_natCast_of_lt (by simp only [nV]; omega)]
  calc ((c : ZMod (nV q)) - h).val = ((c : ZMod (nV q)) + (-h)).val := by rw [sub_eq_add_neg]
    _ = ((c : ZMod (nV q)).val + (-h).val) % (nV q) := ZMod.val_add _ _
    _ = (c + (5 * q - h.val)) % (5 * q) := by rw [hcv, hneg]

/-
Pure natural-number core of maximality: for each non-edge value `g ∈ [1,(5q-1)/2] \ D₂`
there is a common-neighbour value `c` (explicit witness table of §3).
-/
set_option maxHeartbeats 4000000 in
omit [NeZero (nV q)] in
theorem saturated_nat (hq : Odd q) (hq15 : 15 ≤ q) (g : ℕ)
    (hg1 : 1 ≤ g) (hg2 : 2 * g ≤ 5 * q - 1) (hgd : ¬ inD2 q g) :
    ∃ c : ℕ, c < 5 * q ∧ inD2 q (min c (5 * q - c)) ∧
      inD2 q (min ((c + (5 * q - g)) % (5 * q)) (5 * q - (c + (5 * q - g)) % (5 * q))) := by
  obtain ⟨ k, hk ⟩ := hq;
  by_cases h_case : g ≤ k - 4;
  · use g + 5 * k + 2;
    unfold inD2;
    rw [ show ( g + 5 * k + 2 + ( 5 * q - g ) ) = 5 * q + ( 5 * k + 2 ) by omega ];
    norm_num [ Nat.add_mod, Nat.mod_eq_of_lt ( by linarith : 5 * k + 2 < 5 * q ) ];
    omega;
  · by_cases h_case : g = k - 3;
    · use 5 * k + 2;
      rcases k with ( _ | _ | _ | _ | k ) <;> simp_all +arith +decide [ inD2 ];
      rw [ Nat.mod_eq_sub_mod ] <;> norm_num [ Nat.add_sub_add_left, Nat.mul_succ ];
      · rw [ Nat.mod_eq_of_lt ] <;> omega;
      · omega;
    · by_cases h_case : g ≤ 2 * k;
      · by_cases h_case : g ≤ 8;
        · interval_cases g <;> simp_all +decide only [inD2];
          any_goals omega;
          · use 4 * k + 5;
            rcases k with ( _ | _ | _ | _ | _ | _ | _ | _ | _ | k ) <;> simp +arith +decide at *;
          · use 6 * k + 4;
            rcases k with ( _ | _ | _ | _ | _ | _ | k ) <;> simp +arith +decide at *;
            interval_cases k <;> trivial;
          · use 4 * k + 5;
            rcases k with ( _ | _ | _ | _ | _ | _ | _ | k ) <;> simp_all +arith +decide;
            interval_cases k <;> trivial;
          · use 4 * k + 9;
            rcases k with ( _ | _ | _ | _ | _ | _ | _ | _ | _ | k ) <;> simp +arith +decide at *;
            interval_cases k <;> trivial;
        · use g + 4 * k - 2;
          unfold inD2 at *;
          rw [ show ( g + 4 * k - 2 + ( 5 * q - g ) ) = 5 * q + ( 4 * k - 2 ) by omega ];
          rw [ Nat.add_mod ] ; norm_num [ Nat.mod_eq_of_lt ( by omega : 4 * k - 2 < 5 * q ) ] ; omega;
      · by_cases h_case : 2 * k + 2 ≤ g ∧ g ≤ 4 * k - 3;
        · by_cases h_case : g = 2 * k + 2 ∨ g = 2 * k + 3 ∨ g = 2 * k + 5;
          · rcases h_case with ( rfl | rfl | rfl ) <;> simp_all +arith +decide [ inD2 ];
            · use 6 * k;
              rw [ Nat.mod_eq_sub_mod ] <;> norm_num;
              · rw [ Nat.mod_eq_of_lt ] <;> omega;
              · omega;
            · use 6 * k + 4;
              rw [ Nat.mod_eq_sub_mod ] <;> norm_num;
              · rw [ Nat.mod_eq_of_lt ] <;> omega;
              · omega;
            · use 6 * k + 5;
              rw [ Nat.mod_eq_sub_mod ] <;> norm_num;
              · rw [ Nat.mod_eq_of_lt ] <;> omega;
              · omega;
          · use 2 * k + 1 + g;
            simp_all +decide [ inD2 ];
            rw [ show 2 * k + 1 + g + ( 5 * ( 2 * k + 1 ) - g ) = 5 * ( 2 * k + 1 ) + ( 2 * k + 1 ) by omega ] ; norm_num [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ];
            grind +splitImp;
        · by_cases h_case : g = 4 * k - 1 ∨ g = 4 * k + 2 ∨ g = 4 * k + 3 ∨ g = 4 * k + 4 ∨ g = 4 * k + 6;
          · rcases h_case with ( rfl | rfl | rfl | rfl | rfl ) <;> simp_all +arith +decide;
            · use 6 * k;
              rcases k with ( _ | _ | _ | _ | k ) <;> simp_all +arith +decide [ Nat.mul_succ ];
              rw [ show 6 * k + ( 5 * ( 2 * k ) + 30 - 4 * k ) + 24 = 5 * ( 2 * k ) + 45 + ( 2 * k + 9 ) by omega ] ; norm_num [ Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ];
              simp +arith +decide [ inD2 ];
              rw [ Nat.mod_eq_of_lt ] <;> omega;
            · use 2 * k + 1;
              unfold inD2; simp +arith +decide ;
              rw [ Nat.mod_eq_of_lt ] <;> omega;
            · use 6 * k + 4;
              unfold inD2; simp +arith +decide ;
              rw [ Nat.mod_eq_sub_mod ] <;> norm_num;
              · rw [ Nat.mod_eq_of_lt ] <;> omega;
              · omega;
            · use 6 * k + 5;
              unfold inD2; simp +arith +decide ;
              rw [ show 5 * ( 2 * k ) + 1 - 4 * k = 6 * k + 1 by rw [ Nat.sub_eq_of_eq_add ] ; ring ] ; ring_nf ;
              rw [ show ( 6 + k * 12 ) = ( 5 + k * 10 ) + ( 1 + k * 2 ) by ring, Nat.add_mod ] ; norm_num [ Nat.mod_eq_of_lt ( by linarith : 1 + k * 2 < 5 + k * 10 ) ] ; ring_nf ;
              grind;
            · use 6 * k + 7;
              unfold inD2; simp +arith +decide ;
              rw [ Nat.mod_eq_sub_mod ] <;> norm_num;
              · rw [ Nat.mod_eq_of_lt ]; all_goals omega;
              · omega;
          · unfold inD2 at *; omega;

/-- The common-neighbour existence for a non-edge, at the level of `ZMod (5q)`:
if `g ≠ 0` is a non-edge value then there is `c` with `‖c‖, ‖c-g‖ ∈ D₂`. -/
theorem saturated_core (hq : Odd q) (hq15 : 15 ≤ q) (g : ZMod (nV q)) (hg0 : g ≠ 0)
    (hgd : ¬ inD2 q (cyclicNorm (nV q) g)) :
    ∃ c : ZMod (nV q),
      inD2 q (cyclicNorm (nV q) c) ∧ inD2 q (cyclicNorm (nV q) (c - g)) := by
  have hgv : 0 < g.val := ZMod.val_pos.mpr hg0
  have hgvlt : g.val < 5 * q := by have := ZMod.val_lt g; simpa [nV] using this
  have hnorm_c : ∀ c : ℕ, c < 5 * q →
      cyclicNorm (nV q) (c : ZMod (nV q)) = min c (5 * q - c) := by
    intro c hc
    rw [cyclicNorm_natCast q c (by simp only [nV]; omega)]
  by_cases hcase : 2 * g.val ≤ 5 * q - 1
  · have hnd : ¬ inD2 q g.val := by
      have hcn : cyclicNorm (nV q) g = g.val := by
        unfold cyclicNorm; simp only [nV]; rw [min_eq_left (by omega)]
      rwa [hcn] at hgd
    obtain ⟨c, hc5, hcn, hdn⟩ := saturated_nat q hq hq15 g.val hgv hcase hnd
    refine ⟨(c : ZMod (nV q)), ?_, ?_⟩
    · rw [hnorm_c c hc5]; exact hcn
    · unfold cyclicNorm; rw [val_natCast_sub q c hc5 g hg0]; simp only [nV]; exact hdn
  · -- reflection: work with `-g`
    have hgne : (-g) ≠ 0 := neg_ne_zero.mpr hg0
    have hg'v : (-g).val = 5 * q - g.val := by
      rw [ZMod.neg_val']
      have hlt : (nV q - g.val) < nV q := by simp only [nV]; omega
      simp only [nV] at hlt ⊢; rw [Nat.mod_eq_of_lt hlt]
    have hg'pos : 0 < (-g).val := by rw [hg'v]; omega
    have hg'2 : 2 * (-g).val ≤ 5 * q - 1 := by
      rw [hg'v]
      have : 5 * q + 1 ≤ 2 * g.val := by rcases hq with ⟨k, hk⟩; omega
      omega
    have hnd : ¬ inD2 q (-g).val := by
      have hcn : cyclicNorm (nV q) (-g) = (-g).val := by
        unfold cyclicNorm; rw [min_eq_left]; rw [hg'v]; simp only [nV]; omega
      rw [cyclicNorm_neg] at hcn
      rwa [hcn] at hgd
    obtain ⟨c, hc5, hcn, hdn⟩ := saturated_nat q hq hq15 (-g).val hg'pos hg'2 hnd
    refine ⟨-(c : ZMod (nV q)), ?_, ?_⟩
    · rw [cyclicNorm_neg, hnorm_c c hc5]; exact hcn
    · have hrw : -(c : ZMod (nV q)) - g = -((c : ZMod (nV q)) - (-g)) := by ring
      rw [hrw, cyclicNorm_neg]
      unfold cyclicNorm; rw [val_natCast_sub q c hc5 (-g) hgne]; simp only [nV]; exact hdn

theorem G2_saturated (hq : Odd q) (hq15 : 15 ≤ q) :
    ∀ u v : ZMod (nV q), u ≠ v → ¬(G2 q).Adj u v →
      ∃ w, (G2 q).Adj u w ∧ (G2 q).Adj v w := by
  intro u v huv hnadj
  have hg0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hgd : ¬ inD2 q (cyclicNorm (nV q) (u - v)) := by
    rw [G2_adj_iff] at hnadj; tauto
  obtain ⟨c, hcn, hdn⟩ := saturated_core q hq hq15 (u - v) hg0 hgd
  refine ⟨v + c, ?_, ?_⟩
  · rw [G2_adj_iff]
    refine ⟨?_, ?_⟩
    · intro h
      apply not_inD2_zero q hq15
      have hcg : c - (u - v) = 0 := by
        have huvc : u = v + c := h
        rw [huvc]; ring
      rw [hcg, cyclicNorm_zero] at hdn; exact hdn
    · have hrw : u - (v + c) = -(c - (u - v)) := by ring
      rw [hrw, cyclicNorm_neg]; exact hdn
  · rw [G2_adj_iff]
    refine ⟨?_, ?_⟩
    · intro h
      apply not_inD2_zero q hq15
      have hc0 : c = 0 := by
        have h2 : v + c = v + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h2
      rw [hc0, cyclicNorm_zero] at hcn; exact hcn
    · have hrw : v - (v + c) = -c := by ring
      rw [hrw, cyclicNorm_neg]; exact hcn

/-
PROVIDED SOLUTION (Lemma 4, deletion-criticality). By vertex-transitivity remove the
edge {0, d}, d ∈ D₂. In chain coordinates (x, i) ↦ x + iq, take S of size q+2 whose only
adjacent pair is {0, d}:
Template A (d = q): chain 0 ↦ {0,1,3}; chains 1,2,4 ↦ {0}; chain 3 ↦ {4};
  chains [5, q-5] ↦ {4}; chain q-4 ↦ {3}; chain q-3 ↦ {4}; chains q-2, q-1 ↦ {3}.
Template B (d = 2q-e, e ∈ {1,2,4}): chain 0 ↦ {0,2}; chain q-e ↦ {4,1};
  chains 1,2,4 (and 3 iff e = 1) ↦ {1}; all other chains ↦ {0}.
Template C (d = 2q+k, k ∈ {3} ∪ [5,(q-1)/2], (q,k) ≠ (15,7)): chains 0 and k ↦ {0,2};
  chains (0,k) ∪ (k, q-5] ↦ {1}; chains [q-4, q-1] ↦ {0}.
Exception (q,k) = (15,7): chains 0 ↦ {0,3}, 7 ↦ {2,4}, 14 ↦ {2},
  {3,5,6,10,11,12,13} ↦ {3}, {1,2,4,8,9} ↦ {4}.
Each template is checked against the offset rules f of Lemma 2's decomposition; the unique
violating pair corresponds to the removed edge (details in conjecture2_proof.md §4).
-/

end Conjecture2
