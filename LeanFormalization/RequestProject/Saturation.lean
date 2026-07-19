import RequestProject.IndepBound

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/-- The cyclic norm of `0` is `0`. -/
theorem cyclicNorm_zero : cyclicNorm (nV q) (0 : ZMod (nV q)) = 0 := by
  simp [cyclicNorm]

/- `0 ∉ D₂` for `q ≥ 15`. -/
omit [NeZero (nV q)] in
theorem not_inD2_zero (h15 : 15 ≤ q) : ¬ inD2 q 0 := by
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

/- Pure natural-number core of maximality: for each non-edge value `g ∈ [1,(5q-1)/2] \ D₂`
there is a common-neighbour value `c` (explicit witness table).  Odd and even use genuinely
different witness tables, so this dispatches on parity. -/
set_option maxHeartbeats 8000000 in
omit [NeZero (nV q)] in
theorem saturated_nat (hgood : Good q) (g : ℕ)
    (hg1 : 1 ≤ g) (hg2 : 2 * g ≤ 5 * q - 1) (hgd : ¬ inD2 q g) :
    ∃ c : ℕ, c < 5 * q ∧ inD2 q (min c (5 * q - c)) ∧
      inD2 q (min ((c + (5 * q - g)) % (5 * q)) (5 * q - (c + (5 * q - g)) % (5 * q))) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · -- odd branch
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
  · -- even branch
    unfold inD2 at hgd
    have hq_even : Even q := hq
    -- Extract the negation of each D2 condition
    have hg_ne_q : g ≠ q := fun h => hgd (Or.inl h)
    have hg_ne_2q4 : g ≠ 2*q - 4 := fun h => hgd (Or.inr (Or.inl h))
    have hg_ne_2q2 : g ≠ 2*q - 2 := fun h => hgd (Or.inr (Or.inr (Or.inl h)))
    have hg_ne_2q1 : g ≠ 2*q - 1 := fun h => hgd (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hg_ne_2q3 : g ≠ 2*q + 3 := fun h => hgd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hg_not_large : ¬(2*q + 5 ≤ g ∧ 2*g ≤ 5*q) := fun h => hgd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    -- From hg_not_large and hg2, we get g < 2q + 5
    have hg_upper : g < 2 * q + 5 := by omega
    -- Case analysis on g
    -- First handle special small values: g = 5, 6, 7, 8
    by_cases hg5 : g = 5
    · use 2 * q + 3
      subst hg5
      have hc_lt : 2 * q + 3 < 5 * q := by omega
      have hmin1 : min (2 * q + 3) (5 * q - (2 * q + 3)) = 2 * q + 3 := by
        rw [min_eq_left]; omega
      have hmod_val : (2 * q + 3 + (5 * q - 5)) % (5 * q) = 2 * q - 2 := by
        have h1 : 2 * q + 3 + (5 * q - 5) = 5 * q + (2 * q - 2) := by omega
        rw [h1, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hmin2 : min (2 * q - 2) (5 * q - (2 * q - 2)) = 2 * q - 2 := by
        rw [min_eq_left]; omega
      refine ⟨hc_lt, ?_, ?_⟩
      · simp [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · simp [hmod_val, hmin2]; exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hg6 : g = 6
      · use 3 * q + 1
        subst hg6
        have hc_lt : 3 * q + 1 < 5 * q := by omega
        -- min(3q+1, 5q-(3q+1)) = min(3q+1, 2q-1) = 2q-1
        have hmin1 : min (3 * q + 1) (5 * q - (3 * q + 1)) = 2 * q - 1 := by
          have h1 : 5 * q - (3 * q + 1) = 2 * q - 1 := by omega
          rw [h1]
          exact min_eq_right (by omega : 2 * q - 1 ≤ 3 * q + 1)
        -- (3q+1 + 5q-6) % 5q = (8q-5) % 5q = 3q-5
        have hmod_val : (3 * q + 1 + (5 * q - 6)) % (5 * q) = 3 * q - 5 := by
          have : 3 * q + 1 + (5 * q - 6) = 5 * q + (3 * q - 5) := by omega
          rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        -- min(3q-5, 5q-(3q-5)) = min(3q-5, 2q+5) = 2q+5 for q ≥ 18
        have hmin2 : min (3 * q - 5) (5 * q - (3 * q - 5)) = 2 * q + 5 := by
          have h1 : 5 * q - (3 * q - 5) = 2 * q + 5 := by omega
          rw [h1]
          exact min_eq_right (by omega : 2 * q + 5 ≤ 3 * q - 5)
        refine ⟨hc_lt, ?_, ?_⟩
        · simp [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · simp [hmod_val, hmin2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
      · by_cases hg7 : g = 7
        · use 2 * q + 3
          subst hg7
          have hc_lt : 2 * q + 3 < 5 * q := by omega
          have hmin1 : min (2 * q + 3) (5 * q - (2 * q + 3)) = 2 * q + 3 := by
            have h1 : 5 * q - (2 * q + 3) = 3 * q - 3 := by omega
            rw [h1]; exact min_eq_left (by omega : 2 * q + 3 ≤ 3 * q - 3)
          have hmod_val : (2 * q + 3 + (5 * q - 7)) % (5 * q) = 2 * q - 4 := by
            have : 2 * q + 3 + (5 * q - 7) = 5 * q + (2 * q - 4) := by omega
            rw [this, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have hmin2 : min (2 * q - 4) (5 * q - (2 * q - 4)) = 2 * q - 4 := by
            rw [min_eq_left]; omega
          refine ⟨hc_lt, ?_, ?_⟩
          · simp [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · simp [hmod_val, hmin2]; exact Or.inr (Or.inl rfl)
        · by_cases hg8 : g = 8
          · use 2 * q + 7
            subst hg8
            have hc_lt : 2 * q + 7 < 5 * q := by omega
            have hmin1 : min (2 * q + 7) (5 * q - (2 * q + 7)) = 2 * q + 7 := by
              have h1 : 5 * q - (2 * q + 7) = 3 * q - 7 := by omega
              rw [h1]; exact min_eq_left (by omega : 2 * q + 7 ≤ 3 * q - 7)
            have hmod_val : (2 * q + 7 + (5 * q - 8)) % (5 * q) = 2 * q - 1 := by
              have : 2 * q + 7 + (5 * q - 8) = 5 * q + (2 * q - 1) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
            have hmin2 : min (2 * q - 1) (5 * q - (2 * q - 1)) = 2 * q - 1 := by
              rw [min_eq_left]; omega
            refine ⟨hc_lt, ?_, ?_⟩
            · simp [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
            · simp [hmod_val, hmin2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · -- Now handle g ≤ (q-9)/2 or g = (q-7)/2
            -- Since q is even, let k = q / 2, so q = 2k and (5q-1)/2 = 5k - 1
            obtain ⟨k, rfl⟩ := hq_even
            have hk_ge : k ≥ 9 := by omega
            by_cases hg_small : g ≤ (k + k - 9) / 2
            · -- Case: g ∈ [1, (q-9)/2]
              have hg_bound : g ≤ (k + k - 9) / 2 := hg_small
              have hk_div : (5 * (k + k) - 1) / 2 = 5 * k - 1 := by omega
              have hg_bound : g ≤ (k + k - 9) / 2 := hg_small
              by_cases hg1 : g = 1
              · -- Special case g = 1: use c = 5k - 2
                subst hg1
                use 5 * k - 2
                have hc_lt : 5 * k - 2 < 5 * (k + k) := by omega
                have hc_eq : 5 * k - 2 = 5 * k - 2 := rfl
                -- min(5k-2, 10k - (5k-2)) = min(5k-2, 5k+2) = 5k-2
                have hc_norm : min (5 * k - 2) (5 * (k + k) - (5 * k - 2)) = 5 * k - 2 := by
                  rw [min_eq_left]
                  have h1 : 5 * (k + k) - (5 * k - 2) = 5 * k + 2 := by omega
                  rw [h1]
                  omega
                -- (5k-2 + 10k - 1) % 10k = (15k - 3) % 10k = 5k - 3
                have hmod_val : (5 * k - 2 + (5 * (k + k) - 1)) % (5 * (k + k)) = 5 * k - 3 := by
                  have h1 : 5 * k - 2 + (5 * (k + k) - 1) = 5 * (k + k) + (5 * k - 3) := by omega
                  rw [h1, Nat.add_mod_left]
                  exact Nat.mod_eq_of_lt (by omega)
                have hc2_norm : min (5 * k - 3) (5 * (k + k) - (5 * k - 3)) = 5 * k - 3 := by
                  rw [min_eq_left]
                  have h1 : 5 * (k + k) - (5 * k - 3) = 5 * k + 3 := by omega
                  rw [h1]
                  omega
                refine ⟨hc_lt, ?_, ?_⟩
                · rw [hc_norm]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                · rw [hmod_val, hc2_norm]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
              · -- g ∈ [2, (q-9)/2]: use c = g + (5q-1)/2 = g + 5k - 1
                have hg2 : 2 ≤ g := by omega
                use g + (5 * (k + k) - 1) / 2
                have hc_lt : g + (5 * (k + k) - 1) / 2 < 5 * (k + k) := by omega
                have hc_eq : g + (5 * (k + k) - 1) / 2 = g + 5 * k - 1 := by
                  rw [hk_div]; omega
                -- min(c, 5q-c) = 5k + 1 - g since g ≥ 2 implies c > 5q/2
                have hc_norm : min (g + 5 * k - 1) (5 * (k + k) - (g + 5 * k - 1)) = 5 * k + 1 - g := by
                  have h1 : 5 * (k + k) - (g + 5 * k - 1) = 5 * k + 1 - g := by omega
                  have hg_le : g ≤ 5 * k + 1 := by omega
                  rw [h1, min_eq_right]
                  -- Goal: 5 * k + 1 - g ≤ g + 5 * k - 1
                  -- This is equivalent to 2 ≤ 2g, i.e., g ≥ 1
                  omega
                -- (c + (5q - g)) % (5q) = 5k - 1
                have hmod_val : (g + (5 * (k + k) - 1) / 2 + (5 * (k + k) - g)) % (5 * (k + k)) = 5 * k - 1 := by
                  have h1 : g + (5 * (k + k) - 1) / 2 + (5 * (k + k) - g) = 5 * (k + k) + (5 * k - 1) := by omega
                  rw [h1, Nat.add_mod_left]
                  exact Nat.mod_eq_of_lt (by omega)
                refine ⟨hc_lt, ?_, ?_⟩
                · rw [hc_eq, hc_norm]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                · rw [hmod_val]
                  simp only [inD2]
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
            · -- At this point hg_small : ¬(g ≤ (k + k - 9) / 2), i.e., g > (k + k - 9) / 2
              have hg_not_small : 2 * g > k + k - 9 := by
                have h : ¬(g ≤ (k + k - 9) / 2) := hg_small
                omega
              clear hg_small
              by_cases hg_eq_half : 2 * g = k + k - 7
              · -- Case: g = (q-7)/2 - but q = k + k is even, so q - 7 is odd, 2*g is even: impossible
                have h1 : (k + k - 7) % 2 = 1 := by omega
                have h2 : (2 * g) % 2 = 0 := by omega
                omega
              · -- Catch-all: g ∈ [9, q-1] or g ≥ q
                -- We have: g > (2k-9)/2, g ≠ 2k, g < 4k+5, 2g ≤ 10k-1
                -- Case split based on value of g
                by_cases hg_lt_q : g < k + k
                · -- Case g ∈ [(2k-9)/2+1, 2k-1]: use c = g + 4k - 4
                  -- But first check if g is one of the special small values
                  by_cases hg2' : g = 2
                  · -- g = 2: use c = 5k - 2
                    subst hg2'
                    use 5 * k - 2
                    have hc_lt : 5 * k - 2 < 5 * (k + k) := by omega
                    have hc_norm : min (5 * k - 2) (5 * (k + k) - (5 * k - 2)) = 5 * k - 2 := by
                      have h1 : 5 * (k + k) - (5 * k - 2) = 5 * k + 2 := by omega
                      rw [h1]; exact min_eq_left (by omega)
                    have hmod_val : (5 * k - 2 + (5 * (k + k) - 2)) % (5 * (k + k)) = 5 * k - 4 := by
                      have h1 : 5 * k - 2 + (5 * (k + k) - 2) = 5 * (k + k) + (5 * k - 4) := by omega
                      rw [h1, Nat.add_mod_left]
                      exact Nat.mod_eq_of_lt (by omega)
                    have hc2_norm : min (5 * k - 4) (5 * (k + k) - (5 * k - 4)) = 5 * k - 4 := by
                      have h1 : 5 * (k + k) - (5 * k - 4) = 5 * k + 4 := by omega
                      rw [h1]; exact min_eq_left (by omega)
                    refine ⟨hc_lt, ?_, ?_⟩
                    · rw [hc_norm]
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                    · rw [hmod_val, hc2_norm]
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                  · by_cases hg3 : g = 3
                    · -- g = 3: use c = 6k - 3
                      subst hg3
                      use 6 * k - 3
                      have hc_lt : 6 * k - 3 < 5 * (k + k) := by omega
                      have hc_norm : min (6 * k - 3) (5 * (k + k) - (6 * k - 3)) = 4 * k + 3 := by
                        have h1 : 5 * (k + k) - (6 * k - 3) = 4 * k + 3 := by omega
                        rw [h1]
                        exact min_eq_right (by omega : 4 * k + 3 ≤ 6 * k - 3)
                      have hmod_val : (6 * k - 3 + (5 * (k + k) - 3)) % (5 * (k + k)) = 6 * k - 6 := by
                        have h1 : 6 * k - 3 + (5 * (k + k) - 3) = 5 * (k + k) + (6 * k - 6) := by omega
                        rw [h1, Nat.add_mod_left]
                        exact Nat.mod_eq_of_lt (by omega)
                      have hc2_norm : min (6 * k - 6) (5 * (k + k) - (6 * k - 6)) = 6 * k - 6 := by
                        have h1 : 5 * (k + k) - (6 * k - 6) = 4 * k + 6 := by omega
                        rw [h1]; exact min_eq_left (by omega)
                      refine ⟨hc_lt, ?_, ?_⟩
                      · rw [hc_norm]
                        -- 4k + 3 = 2q + 3
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) )
                      · rw [hmod_val, hc2_norm]
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                    · by_cases hg4 : g = 4
                      · -- g = 4: use c = 5k - 1
                        subst hg4
                        use 5 * k - 1
                        have hc_lt : 5 * k - 1 < 5 * (k + k) := by omega
                        have hc_norm : min (5 * k - 1) (5 * (k + k) - (5 * k - 1)) = 5 * k - 1 := by
                          have h1 : 5 * (k + k) - (5 * k - 1) = 5 * k + 1 := by omega
                          rw [h1]; exact min_eq_left (by omega)
                        have hmod_val : (5 * k - 1 + (5 * (k + k) - 4)) % (5 * (k + k)) = 5 * k - 5 := by
                          have h1 : 5 * k - 1 + (5 * (k + k) - 4) = 5 * (k + k) + (5 * k - 5) := by omega
                          rw [h1, Nat.add_mod_left]
                          exact Nat.mod_eq_of_lt (by omega)
                        have hc2_norm : min (5 * k - 5) (5 * (k + k) - (5 * k - 5)) = 5 * k - 5 := by
                          have h1 : 5 * (k + k) - (5 * k - 5) = 5 * k + 5 := by omega
                          rw [h1]; exact min_eq_left (by omega)
                        refine ⟨hc_lt, ?_, ?_⟩
                        · rw [hc_norm]
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                        · rw [hmod_val, hc2_norm]
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                      · -- For g ≥ 5 (and g < 2k, g ≠ special values), use c = g + 4k - 4
                        use g + 4 * k - 4
                        have hc_lt : g + 4 * k - 4 < 5 * (k + k) := by omega
                        have hc5qc : 5 * (k + k) - (g + 4 * k - 4) = 6 * k - g + 4 := by omega
                        have hmod_val : (g + 4 * k - 4 + (5 * (k + k) - g)) % (5 * (k + k)) = 4 * k - 4 := by
                          have h1 : g + 4 * k - 4 + (5 * (k + k) - g) = 5 * (k + k) + (4 * k - 4) := by omega
                          rw [h1, Nat.add_mod_left]
                          exact Nat.mod_eq_of_lt (by omega)
                        have hc2_norm : min (4 * k - 4) (5 * (k + k) - (4 * k - 4)) = 4 * k - 4 := by
                          have h1 : 5 * (k + k) - (4 * k - 4) = 6 * k + 4 := by omega
                          rw [h1]; exact min_eq_left (by omega)
                        -- Need to split based on whether g ≤ k + 4 or g > k + 4
                        by_cases hg_case : g ≤ k + 4
                        · -- g ≤ k + 4: min = g + 4k - 4
                          have hmin : min (g + 4 * k - 4) (5 * (k + k) - (g + 4 * k - 4)) = g + 4 * k - 4 := by
                            rw [hc5qc]; exact min_eq_left (by omega)
                          refine ⟨hc_lt, ?_, ?_⟩
                          · rw [hmin]
                            simp only [inD2]
                            -- g ≥ 9 since g ≠ 5, 6, 7, 8
                            have hg_ge_9 : 9 ≤ g := by omega
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                          · rw [hmod_val, hc2_norm]
                            -- 4k - 4 = 2q - 4
                            exact Or.inr (Or.inl (by omega) )
                        · -- g > k + 4: min = 6k - g + 4
                          push_neg at hg_case
                          have hmin : min (g + 4 * k - 4) (5 * (k + k) - (g + 4 * k - 4)) = 6 * k - g + 4 := by
                            rw [hc5qc]; exact min_eq_right (by omega)
                          refine ⟨hc_lt, ?_, ?_⟩
                          · rw [hmin]
                            simp only [inD2]
                            -- g ∈ (k+4, 2k), so 6k - g + 4 ∈ (4k, 6k-5]
                            -- For k ≥ 9: 6k - g + 4 ≥ 6k - (2k-1) + 4 = 4k + 5 ≥ 2q + 5 ✓
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                          · rw [hmod_val, hc2_norm]
                            exact Or.inr (Or.inl (by omega) )
                · -- g ≥ 2k, but g ≠ 2k
                  by_cases hg_eq_q : g = k + k
                  · exact absurd hg_eq_q hg_ne_q
                  · -- g > 2k
                    have hg_gt_q : g > k + k := Nat.lt_of_le_of_ne (Nat.not_lt.mp hg_lt_q) (Ne.symm hg_eq_q)
                    by_cases hg_eq_q1 : g = k + k + 1
                    · -- g = 2k + 1: use c = 6k - 3
                      subst hg_eq_q1
                      use 6 * k - 3
                      have hc_lt : 6 * k - 3 < 5 * (k + k) := by omega
                      have hmin1 : min (6 * k - 3) (5 * (k + k) - (6 * k - 3)) = 4 * k + 3 := by
                        have h1 : 5 * (k + k) - (6 * k - 3) = 4 * k + 3 := by omega
                        rw [h1]
                        exact min_eq_right (by omega : 4 * k + 3 ≤ 6 * k - 3)
                      have hmod_val : (6 * k - 3 + (5 * (k + k) - (k + k + 1))) % (5 * (k + k)) = 4 * k - 4 := by
                        have h1 : 6 * k - 3 + (5 * (k + k) - (k + k + 1)) = 5 * (k + k) + (4 * k - 4) := by omega
                        rw [h1, Nat.add_mod_left]
                        exact Nat.mod_eq_of_lt (by omega)
                      refine ⟨hc_lt, ?_, ?_⟩
                      · rw [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) )
                      · rw [hmod_val]
                        simp only [inD2]
                        exact Or.inr (Or.inl (by omega))
                    · by_cases hg_eq_q2 : g = k + k + 2
                      · -- g = 2k + 2: use c = 6k + 1
                        subst hg_eq_q2
                        use 6 * k + 1
                        have hc_lt : 6 * k + 1 < 5 * (k + k) := by omega
                        have hmin1 : min (6 * k + 1) (5 * (k + k) - (6 * k + 1)) = 4 * k - 1 := by
                          have h1 : 5 * (k + k) - (6 * k + 1) = 4 * k - 1 := by omega
                          rw [h1]
                          exact min_eq_right (by omega : 4 * k - 1 ≤ 6 * k + 1)
                        have hmod_val : (6 * k + 1 + (5 * (k + k) - (k + k + 2))) % (5 * (k + k)) = 4 * k - 1 := by
                          have h1 : 6 * k + 1 + (5 * (k + k) - (k + k + 2)) = 5 * (k + k) + (4 * k - 1) := by omega
                          rw [h1, Nat.add_mod_left]
                          exact Nat.mod_eq_of_lt (by omega)
                        refine ⟨hc_lt, ?_, ?_⟩
                        · rw [hmin1]; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
                        · rw [hmod_val]
                          simp only [inD2]
                          exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
                      · by_cases hg_eq_q3 : g = k + k + 3
                        · -- g = q + 3: use c = 3q + 2 = 6k + 2
                          subst hg_eq_q3
                          use 6 * k + 2
                          have hc_lt : 6 * k + 2 < 5 * (k + k) := by omega
                          have hmin1 : min (6 * k + 2) (5 * (k + k) - (6 * k + 2)) = 4 * k - 2 := by
                            have h1 : 5 * (k + k) - (6 * k + 2) = 4 * k - 2 := by omega
                            rw [h1]
                            exact min_eq_right (by omega : 4 * k - 2 ≤ 6 * k + 2)
                          have hmod_val : (6 * k + 2 + (5 * (k + k) - (k + k + 3))) % (5 * (k + k)) = 4 * k - 1 := by
                            have h1 : 6 * k + 2 + (5 * (k + k) - (k + k + 3)) = 5 * (k + k) + (4 * k - 1) := by omega
                            rw [h1, Nat.add_mod_left]
                            exact Nat.mod_eq_of_lt (by omega)
                          refine ⟨hc_lt, ?_, ?_⟩
                          · rw [hmin1]; exact Or.inr (Or.inr (Or.inl (by omega)))
                          · rw [hmod_val]
                            simp only [inD2]
                            exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
                        · by_cases hg_eq_q4 : g = k + k + 4
                          · -- g = 2k + 4: use c = 6k + 2
                            subst hg_eq_q4
                            use 6 * k + 2
                            have hc_lt : 6 * k + 2 < 5 * (k + k) := by omega
                            have hmin1 : min (6 * k + 2) (5 * (k + k) - (6 * k + 2)) = 4 * k - 2 := by
                              have h1 : 5 * (k + k) - (6 * k + 2) = 4 * k - 2 := by omega
                              rw [h1]
                              exact min_eq_right (by omega : 4 * k - 2 ≤ 6 * k + 2)
                            have hmod_val : (6 * k + 2 + (5 * (k + k) - (k + k + 4))) % (5 * (k + k)) = 4 * k - 2 := by
                              have h1 : 6 * k + 2 + (5 * (k + k) - (k + k + 4)) = 5 * (k + k) + (4 * k - 2) := by omega
                              rw [h1, Nat.add_mod_left]
                              exact Nat.mod_eq_of_lt (by omega)
                            refine ⟨hc_lt, ?_, ?_⟩
                            · rw [hmin1]; exact Or.inr (Or.inr (Or.inl (by omega)))
                            · rw [hmod_val]
                              simp only [inD2]
                              exact Or.inr (Or.inr (Or.inl (by omega)))
                          · -- g ≥ 2k + 5: use c = 2k + g
                            -- Need to handle special case g = 4k separately
                            by_cases hg_eq_4k : g = 4 * k
                            · -- g = 4k = 2q: use c = q (per algorithm line 17)
                              subst hg_eq_4k
                              use k + k
                              have hc_lt : k + k < 5 * (k + k) := by omega
                              have hc_norm : min (k + k) (5 * (k + k) - (k + k)) = k + k := by
                                rw [min_eq_left]; omega
                              have hmod_val : (k + k + (5 * (k + k) - 4 * k)) % (5 * (k + k)) = 8 * k := by
                                have h1 : k + k + (5 * (k + k) - 4 * k) = 8 * k := by omega
                                rw [h1]
                                exact Nat.mod_eq_of_lt (by omega)
                              have hc2_norm : min (8 * k) (5 * (k + k) - 8 * k) = 2 * k := by
                                have h1 : 5 * (k + k) - 8 * k = 2 * k := by omega
                                rw [h1]; exact min_eq_right (by omega)
                              refine ⟨hc_lt, ?_, ?_⟩
                              · rw [hc_norm]; simp only [inD2]; exact Or.inl trivial
                              · rw [hmod_val, hc2_norm]; simp only [inD2]; exact Or.inl (by omega)
                            · -- g ≠ 4k, so g = 4k - 3 or g ≥ 4k + 1
                              by_cases hg_eq_4k_3 : g = 4 * k - 3
                              · -- g = 4k - 3: 8k - g = 4k + 3 = 2q + 3 ∈ D₂
                                subst hg_eq_4k_3
                                have hc_lt : k + k + (4 * k - 3) < 5 * (k + k) := by omega
                                have hmin : min (k + k + (4 * k - 3)) (5 * (k + k) - (k + k + (4 * k - 3))) = 4 * k + 3 := by omega
                                use k + k + (4 * k - 3)
                                refine ⟨hc_lt, ?_, ?_⟩
                                · rw [hmin]
                                  simp only [inD2]
                                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))) )
                                · have hmod_val : (k + k + (4 * k - 3) + (5 * (k + k) - (4 * k - 3))) % (5 * (k + k)) = 2 * k := by
                                    have h1 : k + k + (4 * k - 3) + (5 * (k + k) - (4 * k - 3)) = 5 * (k + k) + (2 * k) := by omega
                                    rw [h1, Nat.add_mod_left]
                                    exact Nat.mod_eq_of_lt (by omega)
                                  rw [hmod_val]
                                  simp only [inD2]
                                  exact Or.inl (by omega)
                              · by_cases hg_eq_4k1 : g = 4 * k + 1
                                · -- g = 4k + 1: use c = k + k + g = 6k + 1
                                  subst hg_eq_4k1
                                  have hc_lt : k + k + (4 * k + 1) < 5 * (k + k) := by omega
                                  have hc_norm : min (k + k + (4 * k + 1)) (5 * (k + k) - (k + k + (4 * k + 1))) = 4 * k - 1 := by
                                    have h1 : 5 * (k + k) - (k + k + (4 * k + 1)) = 4 * k - 1 := by omega
                                    rw [h1]; exact min_eq_right (by omega)
                                  have hmod_val : (k + k + (4 * k + 1) + (5 * (k + k) - (4 * k + 1))) % (5 * (k + k)) = 2 * k := by
                                    have h1 : k + k + (4 * k + 1) + (5 * (k + k) - (4 * k + 1)) = 5 * (k + k) + (2 * k) := by omega
                                    rw [h1, Nat.add_mod_left]
                                    exact Nat.mod_eq_of_lt (by omega)
                                  use k + k + (4 * k + 1)
                                  refine ⟨hc_lt, ?_, ?_⟩
                                  · rw [hc_norm]; simp only [inD2]; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
                                  · rw [hmod_val]; simp only [inD2]; exact Or.inl (by omega)
                                · by_cases hg_eq_4k2 : g = 4 * k + 2
                                  · -- g = 4k + 2: use c = k + k + g = 6k + 2
                                    subst hg_eq_4k2
                                    have hc_lt : k + k + (4 * k + 2) < 5 * (k + k) := by omega
                                    have hc_norm : min (k + k + (4 * k + 2)) (5 * (k + k) - (k + k + (4 * k + 2))) = 4 * k - 2 := by
                                      have h1 : 5 * (k + k) - (k + k + (4 * k + 2)) = 4 * k - 2 := by omega
                                      rw [h1]; exact min_eq_right (by omega)
                                    have hmod_val : (k + k + (4 * k + 2) + (5 * (k + k) - (4 * k + 2))) % (5 * (k + k)) = 2 * k := by
                                      have h1 : k + k + (4 * k + 2) + (5 * (k + k) - (4 * k + 2)) = 5 * (k + k) + (2 * k) := by omega
                                      rw [h1, Nat.add_mod_left]
                                      exact Nat.mod_eq_of_lt (by omega)
                                    use k + k + (4 * k + 2)
                                    refine ⟨hc_lt, ?_, ?_⟩
                                    · rw [hc_norm]; simp only [inD2]; exact Or.inr (Or.inr (Or.inl (by omega)))
                                    · rw [hmod_val]; simp only [inD2]; exact Or.inl (by omega)
                                  · by_cases hg_eq_4k4 : g = 4 * k + 4
                                    · -- g = 4k + 4: use c = k + k + g = 6k + 4
                                      subst hg_eq_4k4
                                      have hc_lt : k + k + (4 * k + 4) < 5 * (k + k) := by omega
                                      have hc_norm : min (k + k + (4 * k + 4)) (5 * (k + k) - (k + k + (4 * k + 4))) = 4 * k - 4 := by
                                        have h1 : 5 * (k + k) - (k + k + (4 * k + 4)) = 4 * k - 4 := by omega
                                        rw [h1]; exact min_eq_right (by omega)
                                      have hmod_val : (k + k + (4 * k + 4) + (5 * (k + k) - (4 * k + 4))) % (5 * (k + k)) = 2 * k := by
                                        have h1 : k + k + (4 * k + 4) + (5 * (k + k) - (4 * k + 4)) = 5 * (k + k) + (2 * k) := by omega
                                        rw [h1, Nat.add_mod_left]
                                        exact Nat.mod_eq_of_lt (by omega)
                                      use k + k + (4 * k + 4)
                                      refine ⟨hc_lt, ?_, ?_⟩
                                      · rw [hc_norm]; simp only [inD2]; exact Or.inr (Or.inl (by omega))
                                      · rw [hmod_val]; simp only [inD2]; exact Or.inl (by omega)
                                    · -- g ∈ (4k-5, 4k+4] \ {4k-3, 4k, 4k+1, 4k+2, 4k+4}
                                      · -- 8k - g ∈ [4k-4, 6k-5] and 8k - g ≠ 4k-4, 4k-2, 4k-1, 4k, 4k+3, 4k+4
                                        · -- For remaining g, we have g ≤ 4k - 6 or g = 4k + 3
                                          have hg_ge : g ≥ 2 * k + 5 := by omega
                                          by_cases hg_le : g ≤ 4 * k - 6
                                          · -- Split at g ≤ 3k vs g > 3k
                                            by_cases hg_le_3k : g ≤ 3 * k
                                            · -- Case g ≤ 3k: use c = k + k + g
                                              have hc_lt : k + k + g < 5 * (k + k) := by omega
                                              have hmin : min (k + k + g) (5 * (k + k) - (k + k + g)) = 2 * k + g := by
                                                have h1 : 5 * (k + k) - (k + k + g) = 8 * k - g := by omega
                                                rw [h1]
                                                have h2 : k + k + g = 2 * k + g := by ring
                                                rw [h2]
                                                exact min_eq_left (by omega : 2 * k + g ≤ 8 * k - g)
                                              use k + k + g
                                              refine ⟨hc_lt, ?_, ?_⟩
                                              · rw [hmin]
                                                simp only [inD2]
                                                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                                              · have hmod_val : (k + k + g + (5 * (k + k) - g)) % (5 * (k + k)) = 2 * k := by
                                                  have h1 : k + k + g + (5 * (k + k) - g) = 5 * (k + k) + (2 * k) := by omega
                                                  rw [h1, Nat.add_mod_left]
                                                  exact Nat.mod_eq_of_lt (by omega)
                                                rw [hmod_val]
                                                simp only [inD2]
                                                exact Or.inl (by omega)
                                            · -- Case g > 3k: use c = 8k - g but min gives 8k - g since g > 3k means 8k - g < 2k + g
                                              push_neg at hg_le_3k
                                              have hc_val : k + k + g < 5 * (k + k) := by omega
                                              -- min(k+k+g, 10k - (k+k+g)) = min(2k+g, 8k-g). Since g > 3k, 8k-g < 2k+g.
                                              have hmin : min (k + k + g) (5 * (k + k) - (k + k + g)) = 8 * k - g := by
                                                have h1 : 5 * (k + k) - (k + k + g) = 8 * k - g := by omega
                                                rw [h1]
                                                have h2 : k + k + g = 2 * k + g := by ring
                                                rw [h2]
                                                exact min_eq_right (by omega : 2 * k + g ≥ 8 * k - g)
                                              use k + k + g
                                              refine ⟨hc_val, ?_, ?_⟩
                                              · rw [hmin]
                                                simp only [inD2]
                                                -- 8k - g ∈ [4k+6, 5k-1] for g ∈ (3k, 4k-6]
                                                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                                              · have hmod_val : (k + k + g + (5 * (k + k) - g)) % (5 * (k + k)) = 2 * k := by
                                                  have h1 : k + k + g + (5 * (k + k) - g) = 5 * (k + k) + (2 * k) := by omega
                                                  rw [h1, Nat.add_mod_left]
                                                  exact Nat.mod_eq_of_lt (by omega)
                                                rw [hmod_val]
                                                simp only [inD2]
                                                exact Or.inl (by omega)
                                          · push_neg at hg_le
                                            -- g ∈ [4k-5, 4k+4] but g ≠ 4k-3, 4k, 4k+1, 4k+2, 4k+4
                                            · -- g = 4k - 5 or g = 4k + 3
                                              by_cases hg_eq_4k_5 : g = 4 * k - 5
                                              · -- g = 4k - 5: use c = k + k + g = 6k - 5
                                                subst hg_eq_4k_5
                                                have hc_lt : k + k + (4 * k - 5) < 5 * (k + k) := by omega
                                                have hc_norm : min (k + k + (4 * k - 5)) (5 * (k + k) - (k + k + (4 * k - 5))) = 4 * k + 5 := by
                                                  have h1 : 5 * (k + k) - (k + k + (4 * k - 5)) = 4 * k + 5 := by omega
                                                  rw [h1]; exact min_eq_right (by omega)
                                                have hmod_val : (k + k + (4 * k - 5) + (5 * (k + k) - (4 * k - 5))) % (5 * (k + k)) = 2 * k := by
                                                  have h1 : k + k + (4 * k - 5) + (5 * (k + k) - (4 * k - 5)) = 5 * (k + k) + (2 * k) := by omega
                                                  rw [h1, Nat.add_mod_left]
                                                  exact Nat.mod_eq_of_lt (by omega)
                                                use k + k + (4 * k - 5)
                                                refine ⟨hc_lt, ?_, ?_⟩
                                                · rw [hc_norm]; simp only [inD2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) )
                                                · rw [hmod_val]; simp only [inD2]; exact Or.inl (by omega)
                                              · -- g must be 4k+3 since all other values in range are excluded
                                                -- g ≥ 4k - 4 (from push_neg at hg_le), g ≠ 4k-5, g < 4k+5
                                                -- g ≠ 4k-4 (hg_ne_2q4), g ≠ 4k-1 (hg_ne_2q1), g ≠ 4k-3, 4k, 4k+1, 4k+2, 4k+4
                                                -- So g = 4k + 3 = 2q + 3
                                                have hg_eq_4k3 : g = 4 * k + 3 := by omega
                                                exfalso; apply hgd
                                                rw [hg_eq_4k3]; ring_nf
                                                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))) )

/-- The common-neighbour existence for a non-edge, at the level of `ZMod (5q)`:
if `g ≠ 0` is a non-edge value then there is `c` with `‖c‖, ‖c-g‖ ∈ D₂`.  This uniform
argument (the even development's) covers both parities: the `2*g.val = 5*q` case is genuine
only for even `q` and vacuous for odd `q`. -/
theorem saturated_core (hgood : Good q) (g : ZMod (nV q)) (hg0 : g ≠ 0)
    (hgd : ¬ inD2 q (cyclicNorm (nV q) g)) :
    ∃ c : ZMod (nV q),
      inD2 q (cyclicNorm (nV q) c) ∧ inD2 q (cyclicNorm (nV q) (c - g)) := by
  have hq15 : 15 ≤ q := hgood.le15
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
    obtain ⟨c, hc5, hcn, hdn⟩ := saturated_nat q hgood g.val hgv hcase hnd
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
      have hne : 2 * g.val ≠ 5 * q := by
        intro heq
        apply hgd
        unfold cyclicNorm inD2
        simp only [nV]
        rw [min_eq_left (by omega)]
        omega
      have : 5 * q + 1 ≤ 2 * g.val := by omega
      omega
    have hnd : ¬ inD2 q (-g).val := by
      have hcn : cyclicNorm (nV q) (-g) = (-g).val := by
        unfold cyclicNorm; rw [min_eq_left]; rw [hg'v]; simp only [nV]; omega
      rw [cyclicNorm_neg] at hcn
      rwa [hcn] at hgd
    obtain ⟨c, hc5, hcn, hdn⟩ := saturated_nat q hgood (-g).val hg'pos hg'2 hnd
    refine ⟨-(c : ZMod (nV q)), ?_, ?_⟩
    · rw [cyclicNorm_neg, hnorm_c c hc5]; exact hcn
    · have hrw : -(c : ZMod (nV q)) - g = -((c : ZMod (nV q)) - (-g)) := by ring
      rw [hrw, cyclicNorm_neg]
      unfold cyclicNorm; rw [val_natCast_sub q c hc5 (-g) hgne]; simp only [nV]; exact hdn

/-- **Saturation.**  Every non-edge of `G2 q` has a common neighbour. -/
theorem G2_saturated (hgood : Good q) :
    ∀ u v : ZMod (nV q), u ≠ v → ¬(G2 q).Adj u v →
      ∃ w, (G2 q).Adj u w ∧ (G2 q).Adj v w := by
  intro u v huv hnadj
  have hg0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hgd : ¬ inD2 q (cyclicNorm (nV q) (u - v)) := by
    rw [G2_adj_iff] at hnadj; tauto
  obtain ⟨c, hcn, hdn⟩ := saturated_core q hgood (u - v) hg0 hgd
  refine ⟨v + c, ?_, ?_⟩
  · rw [G2_adj_iff]
    refine ⟨?_, ?_⟩
    · intro h
      apply not_inD2_zero q hgood.le15
      have hcg : c - (u - v) = 0 := by
        have huvc : u = v + c := h
        rw [huvc]; ring
      rw [hcg, cyclicNorm_zero] at hdn; exact hdn
    · have hrw : u - (v + c) = -(c - (u - v)) := by ring
      rw [hrw, cyclicNorm_neg]; exact hdn
  · rw [G2_adj_iff]
    refine ⟨?_, ?_⟩
    · intro h
      apply not_inD2_zero q hgood.le15
      have hc0 : c = 0 := by
        have h2 : v + c = v + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h2
      rw [hc0, cyclicNorm_zero] at hcn; exact hcn
    · have hrw : v - (v + c) = -c := by ring
      rw [hrw, cyclicNorm_neg]; exact hcn

end DoublySaturated
