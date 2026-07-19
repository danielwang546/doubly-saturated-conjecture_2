import RequestProject.TriangleFree
import RequestProject.LineModel

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/-! ### Reduction of the independence bound to the combinatorial `cyclic_lemma`

We write each vertex `v` in *chain/index* coordinates `(v.val % q, v.val / q)` and collect,
for each chain `a`, the `ZMod 5` indices occurring in an independent set `s`.  The three
facts below (partition count, within-chain `C₅`-independence, cross-chain offset rule) turn
`s` into a valid input for `LineModel.cyclic_lemma`.

Only `offset_nat_core` and `within_nat` need distinct proofs per parity; everything else is
uniform once those two and `cyclic_lemma` take the parity as `Good q`. -/

/-- The cyclic-norm of `↑n - ↑m` written purely arithmetically for `n, m < 5q`. -/
def coordNorm (n m : ℕ) : ℕ :=
  min ((n + (5 * q - m)) % (5 * q)) (5 * q - (n + (5 * q - m)) % (5 * q))

/-- `cyclicNorm` of a difference of natural casts, in arithmetic form. -/
theorem cyclicNorm_sub_nat (n m : ℕ) (hn : n < 5 * q) (hm : m < 5 * q) :
    cyclicNorm (nV q) ((n : ZMod (nV q)) - (m : ZMod (nV q))) = coordNorm q n m := by
  unfold cyclicNorm coordNorm;
  rw [ show ( n : ZMod ( nV q ) ) - m = ( n : ZMod ( nV q ) ) + ( -m : ZMod ( nV q ) ) by ring, ZMod.val_add ];
  simp +decide [ nV, ZMod.neg_val', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm ]

/-- Adjacency in chain coordinates: two distinct vertices given as naturals `< 5q` are
adjacent iff the arithmetic cyclic norm of their difference lies in `D₂`. -/
theorem G2_adj_coord (n m : ℕ) (hn : n < 5 * q) (hm : m < 5 * q) (hnm : n ≠ m) :
    (G2 q).Adj (n : ZMod (nV q)) (m : ZMod (nV q)) ↔ inD2 q (coordNorm q n m) := by
  rw [G2_adj_iff, cyclicNorm_sub_nat q n m hn hm]
  have hne : (n : ZMod (nV q)) ≠ (m : ZMod (nV q)) := by
    intro h
    apply hnm
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by simpa [nV] using hn),
      ZMod.val_natCast_of_lt (by simpa [nV] using hm)] at this
  simp [hne]

/- Cross-chain offset rule (natural-number core): for chains `a < b < q` and indices
`i, j < 5`, the vertices `a + i·q` and `b + j·q` are adjacent iff the index offset
`(j - i) mod 5` equals `fN q (b - a)`.  Odd and even use genuinely different arithmetic. -/
set_option maxHeartbeats 8000000 in
omit [NeZero (nV q)] in
theorem offset_nat_core (hgood : Good q) (d i j : ℕ)
    (hd1 : 1 ≤ d) (hd : d < q) (hi : i < 5) (hj : j < 5) :
    ((j + 5 - i) % 5 = LineModel.fN q d) ↔
      inD2 q (coordNorm q (i * q) (d + j * q)) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · -- odd branch
    unfold coordNorm LineModel.fN inD2;
    have hE : ∃ E : ℕ, E = i + 5 - j ∧ 1 ≤ E ∧ E ≤ 9 := by
      grind;
    obtain ⟨ E, rfl, hE₁, hE₂ ⟩ := hE;
    have h_cong : (i * q + (5 * q - (d + j * q))) % (5 * q) = if (i + 5 - j) ≤ 5 then (i + 5 - j) * q - d else ((i + 5 - j) - 5) * q - d := by
      split_ifs <;> zify at * <;> norm_num at *;
      · rw [ Nat.cast_sub, Nat.cast_sub ] <;> push_cast;
        · rw [ Int.emod_eq_of_lt ] <;> norm_num [ Nat.cast_sub ( by linarith : j ≤ i + 5 ) ] <;> nlinarith;
        · nlinarith only [ hd, hE₁, Nat.sub_add_cancel ( by linarith : j ≤ i + 5 ) ];
        · nlinarith only [ hd, hj, ‹_› ];
      · rw [ Nat.cast_sub ] <;> push_cast;
        · rw [ Nat.cast_sub ] <;> push_cast;
          · rw [ Nat.sub_sub, Nat.cast_sub ] <;> push_cast <;> try nlinarith only [ hd, hd1, hq15, ‹_› ] ;
            rw [ Int.emod_eq_sub_self_emod ] ; ring_nf;
            rw [ Int.emod_eq_of_lt ] <;> nlinarith only [ hd, hd1, hq15, ‹5 + j < i + 5›, hi, hj ];
          · exact le_trans hd.le ( Nat.le_mul_of_pos_left _ ( Nat.sub_pos_of_lt ( by omega ) ) );
        · nlinarith only [ hd, hj ];
    split_ifs at h_cong <;> simp_all +decide only;
    · interval_cases _ : i + 5 - j <;> simp_all +decide only;
      · interval_cases i <;> interval_cases j <;> simp +decide at *;
        grind;
      · interval_cases i <;> interval_cases j <;> simp +decide at *; all_goals grind;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only;
        · grind +qlia;
        · grind;
        · grind +splitIndPred;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only;
        · grind;
        · grind;
        · grind +splitImp;
        · grind;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only;
        · grind;
        · grind +qlia;
        · grind;
        · grind;
        · grind;
    · interval_cases _ : i + 5 - j <;> simp_all +decide only;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only; all_goals grind;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only; all_goals grind;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only; all_goals grind;
      · interval_cases i <;> interval_cases j <;> simp_all +decide only;
        grind
  · -- even branch
    unfold inD2;
    unfold coordNorm
    have hc : (i * q + (5 * q - (d + j * q))) % (5 * q) = (5 - (j + 5 - i) % 5) * q - d := by
      zify;
      rw [ Int.ofNat_sub, Int.ofNat_sub ] <;> norm_num;
      · interval_cases i <;> interval_cases j <;> norm_num <;> ring_nf;
        all_goals rw [ Int.emod_eq_sub_self_emod ] ; ring_nf;
        any_goals rw [ Int.emod_eq_of_lt ] <;> linarith;
        all_goals rw [ Int.emod_eq_add_self_emod ] ; ring_nf;
        any_goals rw [ Int.emod_eq_of_lt ] <;> linarith;
        · rw [ Int.emod_eq_add_self_emod ];
          rw [ Int.emod_eq_of_lt ] <;> linarith;
        · rw [ Int.emod_eq_add_self_emod ] ; ring_nf;
          rw [ Int.emod_eq_of_lt ] <;> linarith;
        · rw [ Int.emod_eq_add_self_emod ] ; ring_nf;
          rw [ Int.emod_eq_of_lt ] <;> linarith;
        · rw [ Int.emod_eq_add_self_emod ] ; ring_nf;
          rw [ Int.emod_eq_of_lt ] <;> linarith;
        · rw [ Int.emod_eq_add_self_emod ] ; ring_nf;
          rw [ Int.emod_eq_of_lt ] <;> linarith;
      · interval_cases i <;> interval_cases j <;> norm_num <;> linarith;
      · nlinarith;
    rcases k : ( j + 5 - i ) % 5 with ( _ | _ | _ | _ | _ | k ) <;> simp_all +arith +decide;
    all_goals rw [ LineModel.fN ] ;
    any_goals omega;
    · rw [ min_eq_right ];
      · lia;
      · omega;
    · split_ifs <;> omega;
    · split_ifs <;> omega;
    · split_ifs <;> omega;
    · split_ifs <;> omega

set_option maxHeartbeats 4000000 in
omit [NeZero (nV q)] in
theorem offset_nat (hgood : Good q) (a b i j : ℕ)
    (hab : a < b) (hb : b < q) (hi : i < 5) (hj : j < 5) :
    ((j + 5 - i) % 5 = LineModel.fN q (b - a)) ↔
      inD2 q (coordNorm q (a + i * q) (b + j * q)) := by
  have hjq : j * q ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
  have hrw : coordNorm q (a + i * q) (b + j * q) = coordNorm q (i * q) ((b - a) + j * q) := by
    unfold coordNorm
    have hinner : a + i * q + (5 * q - (b + j * q)) = i * q + (5 * q - ((b - a) + j * q)) := by
      omega
    rw [hinner]
  rw [hrw]
  exact offset_nat_core q hgood (b - a) i j (by omega) (by omega) hi hj

/- Within-chain rule (natural-number core): two indices `i ≠ j` in the same chain `a` are
adjacent iff their offset is `±1` in `ZMod 5`.  Odd and even use different arithmetic. -/
set_option maxHeartbeats 4000000 in
omit [NeZero (nV q)] in
theorem within_nat (hgood : Good q) (a i j : ℕ)
    (ha : a < q) (hi : i < 5) (hj : j < 5) (hij : i ≠ j) :
    inD2 q (coordNorm q (a + i * q) (a + j * q)) ↔
      ((i + 5 - j) % 5 = 1 ∨ (i + 5 - j) % 5 = 4) := by
  rcases hgood with ⟨hq, hq15⟩ | ⟨hq, hq18⟩
  · -- odd branch
    obtain ⟨ k, rfl ⟩ := hq;
    unfold inD2 coordNorm;
    rw [ show a + i * ( 2 * k + 1 ) + ( 5 * ( 2 * k + 1 ) - ( a + j * ( 2 * k + 1 ) ) ) = ( i + 5 - j ) * ( 2 * k + 1 ) by nlinarith only [ Nat.sub_add_cancel ( show j ≤ i + 5 from by linarith ), Nat.sub_add_cancel ( show a + j * ( 2 * k + 1 ) ≤ 5 * ( 2 * k + 1 ) from by nlinarith ) ] ];
    rw [ Nat.mul_mod_mul_right ];
    interval_cases i <;> interval_cases j <;> simp +decide at hij ⊢;
    all_goals omega
  · -- even branch
    unfold coordNorm;
    rw [ show a + i * q + ( 5 * q - ( a + j * q ) ) = ( i + 5 - j ) * q by
          zify;
          rw [ Nat.cast_sub, Nat.cast_sub ] <;> push_cast <;> nlinarith ];
    rw [ show ( i + 5 - j ) * q % ( 5 * q ) = ( i + 5 - j ) % 5 * q by
          norm_num [ Nat.mul_mod_mul_right ] ];
    interval_cases i <;> interval_cases j <;> simp +decide [ inD2 ] at hij ⊢;
    all_goals omega

/-- The column of `s` at chain `a`: the `ZMod 5` indices of vertices of `s` whose chain
(`val % q`) equals `a`. -/
noncomputable def colOf (s : Finset (ZMod (nV q))) (a : ℕ) : Finset (ZMod 5) :=
  (s.filter (fun v => v.val % q = a)).image (fun v => ((v.val / q : ℕ) : ZMod 5))

omit [NeZero (nV q)] in
/-- Basic membership description of `colOf`. -/
theorem mem_colOf {s : Finset (ZMod (nV q))} {a : ℕ} {x : ZMod 5} :
    x ∈ colOf q s a ↔ ∃ v ∈ s, v.val % q = a ∧ ((v.val / q : ℕ) : ZMod 5) = x := by
  simp only [colOf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, hva⟩, hvx⟩; exact ⟨v, hv, hva, hvx⟩
  · rintro ⟨v, hv, hva, hvx⟩; exact ⟨v, ⟨hv, hva⟩, hvx⟩

/-- `q` is positive. -/
theorem hq_pos : 0 < q := by
  have : (nV q) ≠ 0 := NeZero.ne _
  simp only [nV] at this; omega

/-- The index `v.val / q` is `< 5`. -/
theorem idx_lt5 (v : ZMod (nV q)) : v.val / q < 5 := by
  have h : v.val < 5 * q := by have := ZMod.val_lt v; simpa [nV] using this
  have := hq_pos q
  rw [Nat.div_lt_iff_lt_mul (by omega)]; omega

/- Recover a vertex value from its chain and index coordinates. -/
omit [NeZero (nV q)] in
theorem val_chain_idx (v : ZMod (nV q)) : v.val = v.val % q + (v.val / q) * q := by
  have := Nat.div_add_mod' v.val q; omega

/-- The `ZMod 5` offset of two indices `< 5`, in terms of the natural offset. -/
theorem zmod5_offset (i j : ℕ) (hi : i < 5) (hj : j < 5) :
    ((i : ZMod 5) - (j : ZMod 5)) = (((i + 5 - j) % 5 : ℕ) : ZMod 5) := by
  interval_cases i <;> interval_cases j <;> decide

/-- The columns partition `s`: the total number of points equals `s.card`. -/
theorem colOf_card_sum (h15 : 15 ≤ q) (s : Finset (ZMod (nV q))) :
    (∑ a ∈ Finset.range q, (colOf q s a).card) = s.card := by
  have h_card_eq_sum_card_fiberwise : s.card = ∑ a ∈ Finset.range q, (s.filter (fun v => v.val % q = a)).card := by
    rw [ ← Finset.card_eq_sum_card_fiberwise ];
    exact fun x hx => Finset.mem_range.mpr ( Nat.mod_lt _ ( by positivity ) );
  convert h_card_eq_sum_card_fiberwise.symm using 2;
  convert Finset.card_image_of_injOn _;
  intro v hv w hw; have := idx_lt5 q v; have := idx_lt5 q w; simp_all +decide [ ZMod.natCast_eq_natCast_iff' ] ;
  exact fun h => ZMod.val_injective _ <| by rw [ ← Nat.mod_add_div v.val q, ← Nat.mod_add_div w.val q ] ; simp_all +decide [ Nat.mod_eq_of_lt ] ;

/-- Two distinct vertices of an independent set are non-adjacent, in coordinate form. -/
theorem noadj_coord (s : Finset (ZMod (nV q)))
    (hna : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (G2 q).Adj x y)
    (v w : ZMod (nV q)) (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    ¬ inD2 q (coordNorm q v.val w.val) := by
  have hvlt : v.val < 5 * q := by have := ZMod.val_lt v; simpa [nV] using this
  have hwlt : w.val < 5 * q := by have := ZMod.val_lt w; simpa [nV] using this
  have hne : v.val ≠ w.val := fun h => hvw (ZMod.val_injective _ h)
  have hnadj := hna v hv w hw hvw
  rw [show v = ((v.val : ℕ) : ZMod (nV q)) from (ZMod.natCast_rightInverse v).symm,
      show w = ((w.val : ℕ) : ZMod (nV q)) from (ZMod.natCast_rightInverse w).symm] at hnadj
  rw [G2_adj_coord q v.val w.val hvlt hwlt hne] at hnadj
  simpa using hnadj

/-- Each column is `C₅`-independent. -/
theorem colOf_indep (hgood : Good q) (s : Finset (ZMod (nV q)))
    (hna : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (G2 q).Adj x y) (a : ℕ) :
    LineModel.C5indep (colOf q s a) := by
  intro i hi j hj; unfold colOf at *; simp_all +decide [ Finset.mem_image ] ;
  obtain ⟨ v, ⟨ hv₁, hv₂ ⟩, rfl ⟩ := hi
  obtain ⟨ w, ⟨ hw₁, hw₂ ⟩, rfl ⟩ := hj
  by_cases h_eq : v.val / q = w.val / q;
  · simp +decide [ h_eq ];
  · have h_ne : v ≠ w := by
      grind;
    have h_no_adj : ¬ inD2 q (coordNorm q v.val w.val) := by
      apply noadj_coord q s hna v w hv₁ hw₁ h_ne;
    have := within_nat q hgood a ( v.val / q ) ( w.val / q ) ( show a < q from by linarith [ Nat.mod_lt v.val ( hq_pos q ) ] ) ( idx_lt5 q v ) ( idx_lt5 q w ) h_eq; simp_all +decide [ coordNorm ] ;
    rw [ show v.val = a + v.val / q * q by linarith [ Nat.mod_add_div v.val q ], show w.val = a + w.val / q * q by linarith [ Nat.mod_add_div w.val q ] ] at h_no_adj; simp_all +decide ;
    have := idx_lt5 q v; have := idx_lt5 q w; interval_cases v.val / q <;> interval_cases w.val / q <;> trivial;

/-- The cross-chain constraint holds. -/
theorem colOf_cross (hgood : Good q) (s : Finset (ZMod (nV q)))
    (hna : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (G2 q).Adj x y) (a b : ℕ)
    (hab : a < b) (hb : b < q) :
    ∀ i ∈ colOf q s a, ∀ j ∈ colOf q s b, (j - i : ZMod 5) ≠ LineModel.ftrue q (b - a) := by
  intro i hi j hj;
  obtain ⟨v, hv₁, hv₂⟩ := (mem_colOf q).mp hi
  obtain ⟨w, hw₁, hw₂⟩ := (mem_colOf q).mp hj
  have hvw : v ≠ w := by
    lia
  have hno_adj : ¬ inD2 q (coordNorm q v.val w.val) := by
    apply noadj_coord q s hna v w hv₁ hw₁ hvw;
  have hno_adj' : ¬ inD2 q (coordNorm q (a + (v.val / q) * q) (b + (w.val / q) * q)) := by
    convert hno_adj using 2 ; rw [ ← hv₂.1, ← hw₂.1 ] ; rw [ Nat.mod_add_div' ] ; rw [ Nat.mod_add_div' ] ;
  have := offset_nat q hgood a b (v.val / q) (w.val / q) hab hb (idx_lt5 q v) (idx_lt5 q w);
  have h_cast : ∀ m n : ℕ, m < 5 → n < 5 → (m : ZMod 5) = (n : ZMod 5) → m = n := by
    intro m n hm hn h; interval_cases m <;> interval_cases n <;> simp +decide at h ⊢;
  have := h_cast ( ( w.val / q + 5 - v.val / q ) % 5 ) ( LineModel.fN q ( b - a ) ) ( Nat.mod_lt _ ( by decide ) ) ( by unfold LineModel.fN; split_ifs <;> omega ) ; simp_all +decide [ LineModel.ftrue_eq_fN ] ;
  convert this using 1 ; rw [ ← hw₂.2, ← hv₂.2 ] ; rw [ zmod5_offset ] ; ring_nf;
  · norm_num [ ZMod.natCast_eq_natCast_iff' ];
  · exact idx_lt5 q w;
  · exact idx_lt5 q v

/-- **Independence bound.**  `G2 q` has no independent set of size `q + 2`. -/
theorem G2_no_indep (hgood : Good q) : (G2 q)ᶜ.CliqueFree (q + 2) := by
  intro s hs
  obtain ⟨hclique, hcard⟩ := hs
  have hna : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ (G2 q).Adj x y := by
    intro x hx y hy hxy
    have := hclique hx hy hxy
    rw [SimpleGraph.compl_adj] at this
    exact this.2
  have hle := LineModel.cyclic_lemma q hgood.le15 (colOf q s)
    (colOf_indep q hgood s hna)
    (fun a b hab hb => colOf_cross q hgood s hna a b hab hb)
  rw [colOf_card_sum q hgood.le15 s, hcard] at hle
  omega

end DoublySaturated
