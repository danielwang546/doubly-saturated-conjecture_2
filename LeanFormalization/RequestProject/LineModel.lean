import RequestProject.LineAuto

namespace LineModel

/-- The column occurring `k` positions before `x` (empty if out of range). -/
def colAt (C : ℕ → Finset (ZMod 5)) (x k : ℕ) : Finset (ZMod 5) := if k ≤ x then C (x - k) else ∅

/-- The accumulated "globally forbidden" set after scanning `[0, x)`. -/
def Facc (C : ℕ → Finset (ZMod 5)) : ℕ → Finset (ZMod 5)
  | 0 => ∅
  | x + 1 => Facc C x ∪ (colAt C x 4).image (fun v => v + 2)

/-- The automaton state reached after scanning `[0, x)`. -/
def sigmaSt (C : ℕ → Finset (ZMod 5)) : ℕ → St
  | 0 => (0, 0, 0, 0, 0)
  | x + 1 => succSt (sigmaSt C x) (fmask (C x))

/-
State-correspondence: the automaton state is the tuple of recent masks and `F`.
-/
theorem sigma_corr (C : ℕ → Finset (ZMod 5)) (x : ℕ) :
    sigmaSt C x = (fmask (colAt C x 1), fmask (colAt C x 2), fmask (colAt C x 3),
      fmask (colAt C x 4), fmask (Facc C x)) := by
  induction x <;> simp_all +decide [ sigmaSt, Facc ];
  · unfold colAt; simp +decide [ fmask_empty ] ;
  · simp +decide [ succSt, colAt ];
    split_ifs <;> simp_all +decide [ toF_fmask, or_fmask ]

/-
Membership in the accumulated forbidden set.
-/
theorem Facc_mem (C : ℕ → Finset (ZMod 5)) (x : ℕ) (j : ZMod 5) :
    j ∈ Facc C x ↔ ∃ x', x' + 5 ≤ x ∧ ∃ v ∈ C x', j = v + 2 := by
  induction' x with x ih generalizing j;
  · simp +decide [ Facc ];
  · rw [ show Facc C ( x + 1 ) = Facc C x ∪ ( colAt C x 4 ).image ( fun v => v + 2 ) from rfl, Finset.mem_union ];
    constructor <;> intro h;
    · rcases h with ( h | h );
      · exact ih j |>.1 h |> fun ⟨ x', hx', v, hv, hj ⟩ => ⟨ x', by linarith, v, hv, hj ⟩;
      · by_cases hx : 4 ≤ x <;> simp_all +decide [ colAt ];
        exact ⟨ x - 4, by omega, _, h, by ring ⟩;
    · rcases h with ⟨ x', hx', v, hv, rfl ⟩ ; rcases lt_or_ge x' ( x - 4 ) with hx'' | hx'' <;> simp_all +decide [ colAt ] ;
      · exact Or.inl ⟨ x', by omega, hv ⟩;
      · grind

/-
Any column that `LineValid` permits at position `x < w` is a valid automaton move.
-/
theorem sigma_valid (C : ℕ → Finset (ZMod 5)) (w : ℕ) (h : LineValid w C) (x : ℕ) (hx : x < w) :
    valid (sigmaSt C x) (fmask (C x)) = true := by
  rw [sigma_corr];
  simp +decide [ valid, okD_char1, okD_char2, okD_char3, okD_char4, and_zero_disjoint ];
  constructor;
  · refine' ⟨ ⟨ ⟨ _, _ ⟩, _ ⟩, _ ⟩;
    · intro i hi j hj; have := h.2 ( x - 1 ) x; rcases x with ( _ | x ) <;> simp_all +decide ;
      · unfold colAt at hi; aesop;
      · unfold colAt at hi; aesop;
    · unfold colAt;
      split_ifs <;> simp_all +decide [ fgen ];
      exact fun i hi j hj => h.2 ( x - 2 ) x ( by omega ) hx i hi j hj |> fun h => by simpa [ show x - ( x - 2 ) = 2 by omega ] using h;
    · unfold colAt; split_ifs <;> simp_all +decide [ LineValid ] ;
      convert h.2 ( x - 3 ) x ( by omega ) hx using 1;
      rw [ Nat.sub_sub_self ( by linarith ) ];
    · unfold colAt; simp +decide [ fgen ] ;
      split_ifs <;> simp_all +decide [ LineValid ];
      convert h.2 ( x - 4 ) x ( by omega ) hx using 1;
      rw [ Nat.sub_sub_self ( by linarith ) ] ; rfl;
  · rw [ Finset.disjoint_left ] ; intro j hj ; simp_all +decide [ Facc_mem ];
    obtain ⟨ x', hx', v, hv, rfl ⟩ := hj;
    have := h.2 x' x ( by linarith ) hx v hv ( v + 2 ) ; simp_all +decide [ fgen ];
    exact fun h => by have := this h ( by omega ) ( by omega ) ; omega;

/-
Potential induction: the partial potential is bounded by the value function.
-/
theorem sigma_key (C : ℕ → Finset (ZMod 5)) (w : ℕ) (h : LineValid w C) :
    ∀ x, x ≤ w → Vfix.contains (sigmaSt C x, min x 9) = true ∧
      ((∑ y ∈ Finset.range x, (C y).card : ℤ) - x) ≤ Vfix.getD (sigmaSt C x, min x 9) (-1000) := by
  intro x hx; induction' x with n ih <;> simp_all +decide [ Finset.sum_range_succ ] ;
  · exact ⟨ cert_init_contains, by rw [ show sigmaSt C 0 = ( 0, 0, 0, 0, 0 ) from rfl ] ; exact cert_init.symm ▸ by norm_num ⟩;
  · have := ih (Nat.le_of_lt hx);
    have hF := List.all_eq_true.mp LineModel.cert_super ( ( sigmaSt C n, min n 9 ) , Vfix.getD ( sigmaSt C n, min n 9 ) ( -1000 ) ) ( mem_toList_of_contains this.1 );
    have hF' := List.all_eq_true.mp hF ( fmask ( C n ) ) ( ( indepMasks_mem ( C n ) ).mp ( h.1 n ) ) ; simp_all +decide ;
    cases hF' <;> simp_all +decide [ sigmaSt ];
    · exact absurd ‹_› ( by rw [ sigma_valid C w h n hx ] ; decide );
    · grind +suggestions

/-- **Line Lemma.**  Any window of `w ≥ 9` consecutive labels carries at most `w + 1`
points.  (Uniform in the ambient modulus.) -/
theorem line_lemma (w : ℕ) (hw : 9 ≤ w) (C : ℕ → Finset (ZMod 5))
    (h : LineValid w C) : (∑ x ∈ Finset.range w, (C x).card) ≤ w + 1 := by
  obtain ⟨hcont, hle⟩ := sigma_key C w h w le_rfl
  have hmin : min w 9 = 9 := by omega
  rw [hmin] at hcont hle
  -- value at the final state is ≤ 1 by cert_bound
  have hmem := mem_toList_of_contains hcont
  have hb := List.all_eq_true.mp cert_bound _ hmem
  simp only [beq_self_eq_true, if_true, decide_eq_true_eq] at hb
  have hfin : ((∑ y ∈ Finset.range w, (C y).card : ℤ)) ≤ (w : ℤ) + 1 := by
    have := le_trans hle hb; linarith
  exact_mod_cast hfin

/-- The *true* forbidden offset for two chains at cyclic distance `d` in the circulant graph:
`3` for `d ∈ {1,2,4}`, `1` for `d ∈ {q-4, q-2, q-1}` (the near-seam distances), and `2`
otherwise.  This is the `q`-dependent version of `fgen`; the two agree on `d ∈ [1, q-6]`. -/
def ftrue (q d : ℕ) : ZMod 5 :=
  if d = 1 ∨ d = 2 ∨ d = 4 then 3 else if d = q - 4 ∨ d = q - 2 ∨ d = q - 1 then 1 else 2

/-- Natural-number version of `ftrue` (values in `{1,2,3}`). -/
def fN (q d : ℕ) : ℕ :=
  if d = 1 ∨ d = 2 ∨ d = 4 then 3 else if d = q - 4 ∨ d = q - 2 ∨ d = q - 1 then 1 else 2

/-- `ftrue` is the `ZMod 5`-cast of `fN`. -/
theorem ftrue_eq_fN (q d : ℕ) : ftrue q d = ((fN q d : ℕ) : ZMod 5) := by
  unfold ftrue fN; split_ifs <;> rfl

/-- The **twist identity** `f(d) + f(q-d) ≡ -1 (mod 5)` for `1 ≤ d ≤ q-1`, `q ≥ 15`.
This is what glues the two ends of the line together into a cycle. -/
theorem ftrue_twist (q d : ℕ) (hq : 15 ≤ q) (hd1 : 1 ≤ d) (hd2 : d ≤ q - 1) :
    ftrue q d + ftrue q (q - d) = 4 := by
  unfold ftrue
  split_ifs <;> first | decide | omega

/-- `ftrue` and `fgen` agree on the generic range `1 ≤ d ≤ q - 6`. -/
theorem ftrue_eq_fgen (q d : ℕ) (hq : 15 ≤ q) (hd2 : d ≤ q - 6) :
    ftrue q d = fgen d := by
  unfold ftrue fgen
  split_ifs <;> first | rfl | omega

/-- `C₅`-independence is invariant under translating all elements by a constant. -/
theorem C5indep_shift (c : ZMod 5) {s : Finset (ZMod 5)} (h : C5indep s) :
    C5indep (s.image (fun x => x - c)) := by
  intro i hi j hj
  simp only [Finset.mem_image] at hi hj
  obtain ⟨i0, hi0, rfl⟩ := hi
  obtain ⟨j0, hj0, rfl⟩ := hj
  have hkey : (i0 - c) - (j0 - c) = i0 - j0 := by ring
  rw [hkey]; exact h i0 hi0 j0 hj0

/-
Rotating the index by `t` does not change a sum over a full cyclic range.
-/
theorem rotation_sum (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ) (t : ℕ) :
    (∑ m ∈ Finset.range q, f ((t + m) % q)) = ∑ a ∈ Finset.range q, f a := by
  apply Finset.sum_bij (fun m hm => (t + m) % q);
  · exact fun a ha => Finset.mem_range.mpr ( Nat.mod_lt _ hq );
  · exact fun a₁ ha₁ a₂ ha₂ h => Nat.mod_eq_of_lt ( Finset.mem_range.mp ha₁ ) ▸ Nat.mod_eq_of_lt ( Finset.mem_range.mp ha₂ ) ▸ by simpa [ ← ZMod.natCast_eq_natCast_iff' ] using h;
  · intro b hb; use ( ( b + q - t % q ) % q ) ; simp +decide [ Nat.add_mod ] at *;
    exact ⟨ Nat.mod_lt _ hq, by simp +decide [ add_tsub_cancel_of_le ( show t % q ≤ b + q from by linarith [ Nat.mod_lt t hq ] ), Nat.mod_eq_of_lt hb ] ⟩;
  · exact fun _ _ => rfl

/-
Cyclic split of the total point count into a 5-chain seam starting at `s` and the
complementary `q - 5` chains.
-/
theorem cyclic_split (q : ℕ) (hq : 5 ≤ q) (f : ℕ → ℕ) (s : ℕ) (_hs : s < q) :
    (∑ a ∈ Finset.range q, f a) =
      (∑ k ∈ Finset.range 5, f ((s + k) % q)) +
        (∑ l ∈ Finset.range (q - 5), f ((s + 5 + l) % q)) := by
  convert rotation_sum q ( by linarith ) f s |> Eq.symm using 1;
  rw [ ← Finset.sum_range_add_sum_Ico _ ( show 5 ≤ q by linarith ) ];
  norm_num [ add_assoc, Finset.sum_Ico_eq_sum_range ]

/-
Pigeonhole: some 5-chain seam is light, `q · (seam sum) ≤ 5 · (total)`.
-/
theorem light_seam_exists (q : ℕ) (hq : 5 ≤ q) (f : ℕ → ℕ) :
    ∃ s < q, q * (∑ k ∈ Finset.range 5, f ((s + k) % q)) ≤
      5 * (∑ a ∈ Finset.range q, f a) := by
  by_contra! h_contra;
  -- Let `T := ∑ a ∈ range q, f a` and `g s := ∑ k ∈ range 5, f ((s + k) % q)`.
  set T := ∑ a ∈ Finset.range q, f a
  set g := fun s => ∑ k ∈ Finset.range 5, f ((s + k) % q);
  -- Key identity: `∑ s ∈ range q, g s = 5 * T`.
  have h_sum_g : ∑ s ∈ Finset.range q, g s = 5 * T := by
    rw [ Finset.sum_comm ];
    -- By rotation_sum, we have ∑ x ∈ Finset.range q, f ((x + y) % q) = T for any y.
    have h_rotation : ∀ y < q, ∑ x ∈ Finset.range q, f ((x + y) % q) = T := by
      intro y hy; convert rotation_sum q ( by linarith ) f y using 1;
      ac_rfl;
    rw [ Finset.sum_congr rfl fun y hy => h_rotation y ( by linarith [ Finset.mem_range.mp hy ] ), Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm ];
  -- Summing the inequalities `5 * T < q * g s` over all `s < q`, we get `q * (5 * T) < q * (5 * T)`, which is a contradiction.
  have h_sum_contra : ∑ s ∈ Finset.range q, (5 * T) < ∑ s ∈ Finset.range q, (q * g s) := by
    exact Finset.sum_lt_sum_of_nonempty ⟨ _, Finset.mem_range.mpr hq ⟩ fun s hs => h_contra s <| Finset.mem_range.mp hs;
  simp_all +decide [ ← Finset.mul_sum _ _ _ ];
  grind +qlia

/-- The per-label value shift used to unroll the seam complement into a line: chains that
wrap around past `q` get their `ZMod 5` index shifted by `1` (the twist). -/
noncomputable def seamShift (q s l : ℕ) : ZMod 5 := if s + 5 + l < q then 0 else 1

/-- The unrolled line columns: the seam-complement chain `(s+5+l) % q` with the twist shift
applied. -/
noncomputable def Dcol (q : ℕ) (C : ℕ → Finset (ZMod 5)) (s l : ℕ) : Finset (ZMod 5) :=
  (C ((s + 5 + l) % q)).image (fun x => x - seamShift q s l)

/-- The shift is a bijection, so it preserves cardinality. -/
theorem Dcol_card (q : ℕ) (C : ℕ → Finset (ZMod 5)) (s l : ℕ) :
    (Dcol q C s l).card = (C ((s + 5 + l) % q)).card := by
  unfold Dcol
  rw [Finset.card_image_of_injective]
  exact fun a b h => by simpa using h

/-- Each unrolled column is `C₅`-independent. -/
theorem Dcol_indep (q : ℕ) (C : ℕ → Finset (ZMod 5)) (hindep : ∀ a, C5indep (C a))
    (s l : ℕ) : C5indep (Dcol q C s l) :=
  C5indep_shift _ (hindep _)

/-
The cross-constraint for the unrolled columns: this is where the twist identity
`ftrue q d + ftrue q (q-d) = 4` converts the near-seam offsets into the generic `fgen`.
-/
theorem Dcol_cross (q : ℕ) (hq : 15 ≤ q) (C : ℕ → Finset (ZMod 5))
    (hcross : ∀ a b, a < b → b < q → ∀ i ∈ C a, ∀ j ∈ C b,
      (j - i : ZMod 5) ≠ ftrue q (b - a))
    (s : ℕ) (_hs : s < q) (x y : ℕ) (hxy : x < y) (hy : y < q - 5) :
    ∀ i ∈ Dcol q C s x, ∀ j ∈ Dcol q C s y, (j - i : ZMod 5) ≠ fgen (y - x) := by
  intros i hi j hj
  obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
  set d := y - x with hd;
  by_cases hcase : s + 5 + y < q;
  · simp_all +decide [ seamShift ];
    rw [ if_pos ( by linarith ) ];
    convert hcross ( s + 5 + x ) ( s + 5 + y ) ( by linarith ) ( by linarith ) i0 ( by simpa [ Nat.mod_eq_of_lt ( by linarith : s + 5 + x < q ) ] using hi0 ) j0 ( by simpa [ Nat.mod_eq_of_lt ( by linarith : s + 5 + y < q ) ] using hj0 ) using 1;
    rw [ show s + 5 + y - ( s + 5 + x ) = y - x by omega, ftrue_eq_fgen q _ hq ( by omega ) ] ; norm_num;
  · by_cases hcase2 : s + 5 + x < q;
    · -- By `hcross`, we have `i0 - j0 ≠ ftrue q d` where `d = (s + 5 + x) - (s + 5 + y - q) = q - d`.
      have h_cross : i0 - j0 ≠ ftrue q (q - d) := by
        convert hcross ( ( s + 5 + y ) % q ) ( ( s + 5 + x ) % q ) _ _ j0 hj0 i0 hi0 using 1;
        · rw [ Nat.mod_eq_of_lt hcase2, Nat.mod_eq_sub_mod ];
          · rw [ Nat.mod_eq_of_lt ];
            · rw [ show s + 5 + x - ( s + 5 + y - q ) = q - ( y - x ) by omega ];
            · omega;
          · linarith;
        · rw [ Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt ] <;> try omega;
          rw [ Nat.mod_eq_of_lt ] <;> omega;
        · exact Nat.mod_lt _ ( by linarith );
      -- Using `ftrue_twist`, we have `ftrue q (q - d) = 4 - ftrue q d`.
      have h_twist : ftrue q (q - d) = 4 - ftrue q d := by
        have := ftrue_twist q d hq ( Nat.sub_pos_of_lt hxy ) ( Nat.sub_le_of_le_add <| by omega ) ; linear_combination' this;
      unfold seamShift; simp +decide [ hcase, hcase2 ] ;
      contrapose! h_cross; simp_all +decide [ sub_eq_iff_eq_add ] ;
      rw [ ftrue_eq_fgen q ( y - x ) hq ( by omega ) ] ; ring_nf;
      fin_cases i0 <;> trivial;
    · -- Since $s + 5 + x \geq q$ and $s + 5 + y \geq q$, we have $(s + 5 + x) \% q = s + 5 + x - q$ and $(s + 5 + y) \% q = s + 5 + y - q$.
      have h_mod : (s + 5 + x) % q = s + 5 + x - q ∧ (s + 5 + y) % q = s + 5 + y - q := by
        constructor <;> rw [ Nat.mod_eq_sub_mod ] <;> norm_num [ Nat.mod_eq_of_lt ( by omega : s + 5 + x < q + q ), Nat.mod_eq_of_lt ( by omega : s + 5 + y < q + q ) ];
        · rw [ Nat.mod_eq_of_lt ( by omega ) ];
        · linarith;
        · rw [ Nat.mod_eq_of_lt ( by omega ) ];
        · linarith;
      -- Since $s + 5 + x \geq q$ and $s + 5 + y \geq q$, we have $seamShift q s x = 1$ and $seamShift q s y = 1$.
      have h_seamShift : seamShift q s x = 1 ∧ seamShift q s y = 1 := by
        unfold seamShift; aesop;
      convert hcross ( ( s + 5 + x ) % q ) ( ( s + 5 + y ) % q ) _ _ i0 hi0 j0 hj0 using 1 <;> simp +decide [ * ];
      · rw [ show s + 5 + y - q - ( s + 5 + x - q ) = y - x from by omega ];
        exact Eq.symm ( ftrue_eq_fgen q _ hq ( by omega ) );
      · omega;
      · omega

/-- The complement of any 5-chain seam carries at most `q - 4` points.  This is where the
twist identity unrolls the `q - 5` remaining chains into a generic line window and
`line_lemma` applies. -/
theorem rest_bound (q : ℕ) (hq : 15 ≤ q) (C : ℕ → Finset (ZMod 5))
    (hindep : ∀ a, C5indep (C a))
    (hcross : ∀ a b, a < b → b < q → ∀ i ∈ C a, ∀ j ∈ C b,
      (j - i : ZMod 5) ≠ ftrue q (b - a))
    (s : ℕ) (hs : s < q) :
    (∑ l ∈ Finset.range (q - 5), (C ((s + 5 + l) % q)).card) ≤ q - 4 := by
  have hvalid : LineValid (q - 5) (Dcol q C s) :=
    ⟨fun l => Dcol_indep q C hindep s l,
     fun x y hxy hy => Dcol_cross q hq C hcross s hs x y hxy hy⟩
  have hll := line_lemma (q - 5) (by omega) (Dcol q C s) hvalid
  have hsum : (∑ l ∈ Finset.range (q - 5), (C ((s + 5 + l) % q)).card)
      = ∑ l ∈ Finset.range (q - 5), (Dcol q C s l).card := by
    apply Finset.sum_congr rfl
    intro l _; rw [Dcol_card]
  rw [hsum]
  omega

/-- **Cyclic Lemma.**  A cyclic assignment of `C₅`-independent columns to the `q` chains,
respecting the true forbidden offsets, carries at most `q + 1` points.  Proved from
`line_lemma` by removing a light 5-chain seam (pigeonhole) and applying the twist identity
to unroll the remaining `q - 5` chains into a generic line window. -/
theorem cyclic_lemma (q : ℕ) (hq : 15 ≤ q) (C : ℕ → Finset (ZMod 5))
    (hindep : ∀ a, C5indep (C a))
    (hcross : ∀ a b, a < b → b < q → ∀ i ∈ C a, ∀ j ∈ C b,
      (j - i : ZMod 5) ≠ ftrue q (b - a)) :
    (∑ a ∈ Finset.range q, (C a).card) ≤ q + 1 := by
  obtain ⟨s, hs, havg⟩ := light_seam_exists q (by omega) (fun a => (C a).card)
  have hsplit := cyclic_split q (by omega) (fun a => (C a).card) s hs
  have hrest := rest_bound q hq C hindep hcross s hs
  set T := ∑ a ∈ Finset.range q, (C a).card with hT
  set seam := ∑ k ∈ Finset.range 5, (C ((s + k) % q)).card with hseam
  simp only [] at hsplit havg
  have h1 : T ≤ seam + (q - 4) := by rw [hsplit]; omega
  nlinarith [h1, havg, hq, Nat.sub_add_cancel (show 4 ≤ q by omega)]

end LineModel