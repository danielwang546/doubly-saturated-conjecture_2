import RequestProject.S5Defs


namespace DoublySaturated


/-! ## Arithmetic reformulation of the distance set

`inD5` is turned into a purely linear-arithmetic-with-`% 2` predicate so that
`omega` can decide all the membership questions arising below. -/

section Arith

/-- Arithmetic (omega-friendly) form of `inD5`. -/
def inD5' (q d : ℕ) : Prop :=
  d = q ∨ (d % 2 = 0 ∧ 2 * q - 2 ≤ d ∧ d ≤ 3 * q - 4) ∨
    (4 * q - 3 ≤ d ∧ 2 * d ≤ 11 * q - 8)

instance (q : ℕ) : DecidablePred (inD5' q) := fun _ => by unfold inD5'; infer_instance

lemma inD5_iff_inD5' (q d : ℕ) : inD5 q d ↔ inD5' q d := by
  simp [inD5, inD5', Nat.even_iff]

/-- `okD q δ` says that a cyclic difference of absolute value `δ` (with
`0 < δ < 11q-7`) is *not* an edge distance of the graph: neither `δ` nor its
mirror `11q-7-δ` lies in `D(q)`. -/
def okD (q δ : ℕ) : Prop := ¬ inD5' q δ ∧ ¬ inD5' q (11 * q - 7 - δ)

end Arith

/-! ## Transfer between `ZMod (11q-7)` arithmetic and `ℕ` arithmetic -/

section Transfer

variable (q : ℕ) [NeZero (nV5 q)]

lemma cyclicNorm_cast_sub (a b : ℕ) (hba : b < a) (ha : a < nV5 q) :
    cyclicNorm (nV5 q) ((a : ZMod (nV5 q)) - (b : ZMod (nV5 q)))
      = min (a - b) (nV5 q - (a - b)) := by
  have h : ((a : ZMod (nV5 q)) - (b : ZMod (nV5 q))) = ((a - b : ℕ) : ZMod (nV5 q)) := by
    rw [Nat.cast_sub hba.le]
  rw [h, cyclicNorm, ZMod.val_natCast_of_lt (by omega)]

lemma cyclicNorm_cast_sub' (a b : ℕ) (hba : b < a) (ha : a < nV5 q) :
    cyclicNorm (nV5 q) ((b : ZMod (nV5 q)) - (a : ZMod (nV5 q)))
      = min (a - b) (nV5 q - (a - b)) := by
  have hpos : 0 < nV5 q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h : ((b : ZMod (nV5 q)) - (a : ZMod (nV5 q)))
      = ((nV5 q - (a - b) : ℕ) : ZMod (nV5 q)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_sub hba.le]
    ring
  rw [h, cyclicNorm, ZMod.val_natCast_of_lt (by omega), min_comm]
  congr 1
  omega

/-- The basic non-adjacency criterion, phrased entirely in `ℕ`. -/
lemma G5_not_adj_cast (a b : ℕ) (hba : b < a) (ha : a < nV5 q) (h : okD q (a - b)) :
    ¬ (G5 q).Adj (a : ZMod (nV5 q)) (b : ZMod (nV5 q)) := by
  have hpos : 0 < nV5 q := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨h1, h2⟩ := h
  simp only [G5, SimpleGraph.fromRel_adj]
  rintro ⟨-, hor⟩
  rw [cyclicNorm_cast_sub q a b hba ha, cyclicNorm_cast_sub' q a b hba ha] at hor
  have hn : nV5 q = 11 * q - 7 := rfl
  rcases min_cases (a - b) (nV5 q - (a - b)) with ⟨he, -⟩ | ⟨he, -⟩ <;>
    rw [he] at hor <;> rw [inD5_iff_inD5'] at hor <;> rw [← hn] at h2 <;> tauto

lemma cyclicNorm_neg_rm (x : ZMod (nV5 q)) :
    cyclicNorm (nV5 q) (-x) = cyclicNorm (nV5 q) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · haveI : NeZero x := ⟨hx⟩
    have hlt : ZMod.val x < nV5 q := ZMod.val_lt x
    rw [cyclicNorm, cyclicNorm, ZMod.val_neg_of_ne_zero x, min_comm]
    congr 1
    omega

lemma G5_adj_add_rm (x y u : ZMod (nV5 q)) :
    (G5 q).Adj (x + u) (y + u) ↔ (G5 q).Adj x y := by
  simp [G5, SimpleGraph.fromRel_adj, add_sub_add_right_eq_sub]

end Transfer

/-! ## The witness interface -/

section Witness

/-- `HasWit q d` packages an explicit strictly increasing enumeration
`g : ℕ → ℕ` of a set of `q+2` residues in `[0, 11q-7)` containing `0` (at
index `0`) and `d` (at index `p`), all of whose pairwise differences except
the pair `{0, d}` avoid the distance set `D(q)`.  This is exactly the data
needed to produce an independent `(q+2)`-set after deleting the edge `{0,d}`. -/
def HasWit (q d : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, ∃ p : ℕ, p < q + 2 ∧ 0 < p ∧ g 0 = 0 ∧ g p = d ∧
    (∀ a b, a < b → b < q + 2 → g a < g b) ∧
    (∀ b, b < q + 2 → g b < 11 * q - 7) ∧
    (∀ a b, a < b → b < q + 2 → ¬(a = 0 ∧ b = p) → okD q (g b - g a))

variable (q : ℕ) [NeZero (nV5 q)]

/-- From a witness for the distance `d` we obtain, after deleting the edge
`{u, u+d}`, an independent set of size `q+2`. -/
theorem clique_of_hasWit (d : ℕ) (u : ZMod (nV5 q)) (hw : HasWit q d) :
    ¬ ((G5 q) \ SimpleGraph.fromEdgeSet {s(u, u + (d : ZMod (nV5 q)))})ᶜ.CliqueFree (q + 2) := by
  obtain ⟨g, p, hp, hp0, hg0, hgp, hmono, hbd, hok⟩ := hw
  have hn : nV5 q = 11 * q - 7 := rfl
  have hpos : 0 < nV5 q := Nat.pos_of_ne_zero (NeZero.ne _)
  -- casting is injective on the witness indices
  have hcast : ∀ a b, a < q + 2 → b < q + 2 →
      ((g a : ZMod (nV5 q)) = (g b : ZMod (nV5 q))) → a = b := by
    intro a b ha hb hab
    have h1 : g a < nV5 q := by rw [hn]; exact hbd a ha
    have h2 : g b < nV5 q := by rw [hn]; exact hbd b hb
    have : g a = g b := by
      have := congrArg (ZMod.val) hab
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    rcases lt_trichotomy a b with h | h | h
    · exact absurd this (Nat.ne_of_lt (hmono a b h hb))
    · exact h
    · exact absurd this.symm (Nat.ne_of_lt (hmono b a h ha))
  set G' := (G5 q) \ SimpleGraph.fromEdgeSet {s(u, u + (d : ZMod (nV5 q)))} with hG'
  have main : ∀ a b, a < q + 2 → b < q + 2 → a < b →
      G'ᶜ.Adj ((g a : ZMod (nV5 q)) + u) ((g b : ZMod (nV5 q)) + u) := by
    intro a b ha hb hab
    have hne : ((g a : ZMod (nV5 q)) + u) ≠ ((g b : ZMod (nV5 q)) + u) := by
      intro h
      exact absurd (hcast a b ha hb (by simpa using h)) (Nat.ne_of_lt hab)
    rw [SimpleGraph.compl_adj]
    refine ⟨hne, ?_⟩
    rw [hG', SimpleGraph.sdiff_adj]
    rintro ⟨hadj, hedge⟩
    by_cases hspecial : a = 0 ∧ b = p
    · obtain ⟨rfl, rfl⟩ := hspecial
      rw [hg0, hgp] at hne
      apply hedge
      rw [hg0, hgp]
      have e1 : ((0 : ℕ) : ZMod (nV5 q)) + u = u := by simp
      have e2 : ((d : ℕ) : ZMod (nV5 q)) + u = u + (d : ZMod (nV5 q)) := by ring
      rw [e1, e2] at hne ⊢
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨rfl, hne⟩
    · have hlt : g a < g b := hmono a b hab hb
      have hbd' : g b < nV5 q := by rw [hn]; exact hbd b hb
      have := G5_not_adj_cast q (g b) (g a) hlt hbd' (hok a b hab hb hspecial)
      exact this (((G5_adj_add_rm q _ _ u).mp hadj).symm)
  intro hfree
  apply hfree ((Finset.range (q + 2)).image (fun i => ((g i : ZMod (nV5 q)) + u)))
  constructor
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rcases lt_trichotomy a b with h | h | h
    · exact main a b ha hb h
    · exact absurd (by rw [h]) hxy
    · exact (main b a hb ha h).symm
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hcast a b ha hb (by simpa using hab)

end Witness

/-! ## Existence of witnesses: the closed-form table -/

section Table

/-- Class `d = q`: `W = [1, q−2] ∪ {4q−5, 11q−8}`. -/
lemma hasWit_singleton (q m : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) : HasWit q q := by
  refine ⟨fun idx => if idx ≤ q - 2 then idx else if idx = q - 1 then q
      else if idx = q then 4 * q - 5 else 11 * q - 8, q - 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> omega

/-- Class `E, i = 0`, `d = 2q−2`: `W = [1, q−3] ∪ {4q−6, 4q−5, 11q−8}`. -/
lemma hasWit_E0 (q m : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) : HasWit q (2 * q - 2) := by
  refine ⟨fun idx => if idx ≤ q - 3 then idx else if idx = q - 2 then 2 * q - 2
      else if idx = q - 1 then 4 * q - 6 else if idx = q then 4 * q - 5 else 11 * q - 8, q - 2, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> omega

/-- Class `E, i = 1`, `d = 2q`: `W = {1} ∪ [3, q−2] ∪ {q+2, 4q−5, 11q−8}`. -/
lemma hasWit_E1 (q m : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) : HasWit q (2 * q) := by
  refine ⟨fun idx => if idx ≤ 1 then idx else if idx ≤ q - 3 then idx + 1
      else if idx = q - 2 then q + 2 else if idx = q - 1 then 2 * q
      else if idx = q then 4 * q - 5 else 11 * q - 8, q - 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- Class `E, i ≥ 2`, `d = 2q−2+2i`. -/
lemma hasWit_E (q m i : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) (hi2 : 2 ≤ i) (hi : i ≤ m - 1) :
    HasWit q (2 * q - 2 + 2 * i) := by
  refine ⟨fun idx => if idx = 0 then 0 else if idx ≤ m - 1 then 2 * idx - 1
      else if idx ≤ 2 * m - 2 - i then 2 * idx + 2 * i
      else if idx = 2 * m - 1 - i then 2 * q - 2 + 2 * i
      else if idx = 2 * m - i then 3 * q - 2
      else if idx ≤ 2 * m - 1 then q + 2 * i - 2 + 2 * idx
      else if idx = 2 * m then 4 * q - 5 else 11 * q - 8, 2 * m - 1 - i, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> omega

/-- Class `T start`, `d = 4q−3`: `W = [1, q−1] ∪ {4q−4}`. -/
lemma hasWit_Tstart (q m : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) : HasWit q (4 * q - 3) := by
  refine ⟨fun idx => if idx ≤ q - 1 then idx else if idx = q then 4 * q - 4 else 4 * q - 3, q + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> omega

/-- Class `T odd`, `d = 4q−3+2j`, `j ≥ 1`. -/
lemma hasWit_Todd (q m j : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) (hj1 : 1 ≤ j)
    (hj : 2 * (4 * q - 3 + 2 * j) ≤ 11 * q - 8) : HasWit q (4 * q - 3 + 2 * j) := by
  refine ⟨fun idx => if idx = 0 then 0 else if idx ≤ m then 2 * j + 2 * idx - 1
      else if idx ≤ 2 * m then 2 * q - 4 + 2 * idx else 4 * q - 3 + 2 * j, 2 * m + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> first | omega | (exfalso; assumption)

/-- Class `T even, j = 0`, `d = 4q−2`: `W = [2, q−1] ∪ {q+1, 4q−4}`. -/
lemma hasWit_Te0 (q m : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) : HasWit q (4 * q - 2) := by
  refine ⟨fun idx => if idx = 0 then 0 else if idx ≤ q - 2 then idx + 1
      else if idx = q - 1 then q + 1 else if idx = q then 4 * q - 4 else 4 * q - 2, q + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> first | omega | (exfalso; assumption)

/-- Class `T even`, `1 ≤ j ≤ q/2`, `d = 4q−2+2j`. -/
lemma hasWit_TeA (q m j : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    HasWit q (4 * q - 2 + 2 * j) := by
  refine ⟨fun idx => if idx = 0 then 0 else if idx = 1 then 4 * q - 2 + 2 * j
      else if idx ≤ j + 1 then 7 * q - 7 + 2 * idx
      else if idx ≤ q - j + 2 then 7 * q - 6 + j + idx
      else 6 * q - 8 + 2 * j + 2 * idx, 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> first | omega | (exfalso; assumption)

/-- Class `T even`, `j > q/2`, `d = 4q−2+2j`. -/
lemma hasWit_TeB (q m j : ℕ) (hqm : q = 2 * m) (hm : 3 ≤ m) (hjm : m < j)
    (hj : 2 * (4 * q - 2 + 2 * j) ≤ 11 * q - 8) : HasWit q (4 * q - 2 + 2 * j) := by
  refine ⟨fun idx => if idx = 0 then 0 else if idx = 1 then 4 * q - 2 + 2 * j
      else if idx ≤ m + 1 then 7 * q - 7 + 2 * idx
      else 6 * q - 8 + 2 * j + 2 * idx, 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> dsimp only <;> (try simp only [okD, inD5']) <;> split_ifs <;> first | omega | (exfalso; assumption)

/-- Every distance in `D(q)` admits a witness. -/
lemma hasWit_of_inD5 (q : ℕ) (hq : Even q) (h6 : 6 ≤ q) (d : ℕ)
    (hd : inD5 q d) : HasWit q d := by
  obtain ⟨m, hm⟩ := hq
  have hqm : q = 2 * m := by omega
  have hm3 : 3 ≤ m := by omega
  rw [inD5_iff_inD5'] at hd
  rcases hd with rfl | ⟨hpar, h1, h2⟩ | ⟨h1, h2⟩
  · exact hasWit_singleton d m hqm hm3
  · obtain ⟨i, hi⟩ : ∃ i, d = 2 * q - 2 + 2 * i := ⟨(d - (2 * q - 2)) / 2, by omega⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | h | h
    · subst h
      rw [show d = 2 * q - 2 by omega]
      exact hasWit_E0 q m hqm hm3
    · subst h
      rw [show d = 2 * q by omega]
      exact hasWit_E1 q m hqm hm3
    · rw [hi]
      exact hasWit_E q m i hqm hm3 h (by omega)
  · rcases (show d % 2 = 1 ∨ d % 2 = 0 by omega) with hpar | hpar
    · obtain ⟨j, hj⟩ : ∃ j, d = 4 * q - 3 + 2 * j := ⟨(d - (4 * q - 3)) / 2, by omega⟩
      rcases (show j = 0 ∨ 1 ≤ j by omega) with h | h
      · subst h
        rw [show d = 4 * q - 3 by omega]
        exact hasWit_Tstart q m hqm hm3
      · rw [hj]
        exact hasWit_Todd q m j hqm hm3 h (by omega)
    · obtain ⟨j, hj⟩ : ∃ j, d = 4 * q - 2 + 2 * j := ⟨(d - (4 * q - 2)) / 2, by omega⟩
      rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ m) ∨ m < j by omega) with h | ⟨ha, hb⟩ | h
      · subst h
        rw [show d = 4 * q - 2 by omega]
        exact hasWit_Te0 q m hqm hm3
      · rw [hj]
        exact hasWit_TeA q m j hqm hm3 ha hb
      · rw [hj]
        exact hasWit_TeB q m j hqm hm3 h (by omega)

end Table

/-! ## Edge-minimality: removing any edge creates an independent (q+2)-set

For a circulant it suffices to exhibit, for every distance class d ∈ D, an
independent q-set W inside the common non-neighbourhood
V ∖ (N[0] ∪ N[d]): then W ∪ {0, d} is an independent (q+2)-set once the edge
{0, d} is deleted (0 and d are non-adjacent to all of W, and to each other
after deletion).  Translation/negation symmetry transports the witness to an
arbitrary edge (u, v).

Complete closed-form witness table (machine-verified for every even q in
[6, 60]).  Below n = 11q−7, so n−1 = 11q−8; interval notation [a, b] means
all integers, {a, a+2, ...} indicates step 2; witness sets all have exactly
q elements.  D-classes: d = q; the E-classes d = 2q−2+2i for
0 ≤ i ≤ q/2 − 1; the T-classes d ∈ [4q−3, (11q−8)/2] split by parity,
d = 4q−3+2j (odd) and d = 4q−2+2j (even):

  class            | d          | independent q-set W
  -----------------|------------|-----------------------------------------
  singleton        | q          | [1, q−2] ∪ {4q−5, 11q−8}
  E, i = 0         | 2q−2       | [1, q−3] ∪ {4q−6, 4q−5, 11q−8}
  E, i = 1         | 2q         | {1} ∪ [3, q−2] ∪ {q+2, 4q−5, 11q−8}
  E, i ≥ 2         | 2q−2+2i    | {1,3,…,q−3} ∪ {q+2i, q+2i+2, …, 2q−4}
                   |            |   ∪ {3q−2} ∪ {3q, 3q+2, …, 3q+2i−4}
                   |            |   ∪ {4q−5, 11q−8}
  T start          | 4q−3       | [1, q−1] ∪ {4q−4}
  T odd, j ≥ 1     | 4q−3+2j    | {2j+1, 2j+3, …, 2j+q−1}
                   |            |   ∪ {3q−2, 3q, …, 4q−4}
  T even, j = 0    | 4q−2       | [2, q−1] ∪ {q+1, 4q−4}
  T even, 1≤j≤q/2  | 4q−2+2j    | {7q−3+2k : 0 ≤ k < j}
                   |            |   ∪ [7q−4+2j, 8q−4]
                   |            |   ∪ {8q−4+2k : 1 ≤ k < j}
  T even, j > q/2  | 4q−2+2j    | {7q−3+2k : 0 ≤ k < q/2}
                   |            |   ∪ {7q−4+2j+2k : 0 ≤ k < q/2}

Cardinality checks (all equal q): singleton (q−2)+2; E i=0 (q−3)+3;
E i=1 1+(q−4)+3; E i≥2 (q−2)/2 + (q−2i−2)/2 + 1 + (i−1) + 2 = q;
T start (q−1)+1; T odd q/2 + q/2; T even j=0 (q−2)+2;
T even 1≤j≤q/2 j + (q−2j+1) + (j−1) = q; T even j>q/2 q/2 + q/2.

Verification pattern (each cell is linear arithmetic + parity in (q,i,j)):
every element w ∈ W must have cyclicNorm w ∉ D and cyclicNorm (w−d) ∉ D, and
every pair w ≠ w' must have cyclicNorm (w−w') ∉ D.  Worked example for the
T-odd class, d = 4q−3+2j, W = {2j+1..2j+q−1 odd} ∪ {3q−2..4q−4 even}:
  • odd–odd differences: even, ≤ q−2 < 2q−2 and ≠ q (parity: q even) → ∉ D;
  • even–even differences: even, ≤ q−2 → ∉ D;
  • odd–even differences: odd, between (3q−2)−(2j+q−1) = 2q−2j−1 and
    (4q−4)−(2j+1) = 4q−2j−5; odd numbers avoid E and {q} automatically
    (both even for even q); need to avoid T = [4q−3, ⌊n/2⌋]: 4q−2j−5 ≤ 4q−4
    holds iff j ≥ 0 — with j ≥ 1, 4q−2j−5 ≤ 4q−7 < 4q−3 ✓;
  • distances to 0: odds 2j+1..2j+q−1 ≤ 3q/2+... ≤ ⌊n/2⌋ and odd < 4q−3
    for j in range... (for the largest j the top odd elements pass into the
    range ≥ 4q−3? no: 2j+q−1 with d = 4q−3+2j ≤ ⌊n/2⌋ gives
    2j ≤ (3q−2)/2, so 2j+q−1 ≤ (5q)/2 < 4q−3 for q > ...) ✓; evens
    3q−2..4q−4 lie strictly between E and T → ∉ D ✓;
  • distances to d: d−(2j+q−1) = 3q−2 ... d−(2j+1) = 4q−4: odd minus odd =
    even in [3q−2, 4q−4]: above E, below T → ∉ D ✓; d−even ∈
    [2j+1, q+2j−1] odd → ∉ D provided < 4q−3 ✓.
All other rows verify in exactly this style; the two case splits
(E at i ∈ {0,1} vs i ≥ 2; T-even at j ≤ q/2 vs j > q/2) exist because a
single formula's elements would collide with N(d) at the boundary — same
"substitution at the interval top" phenomenon as the proven s=3 family. -/

variable (q : ℕ) [NeZero (nV5 q)]

/-- **Edge-minimality of the family graph.**  Removing any edge leaves an
independent set of size q+2 (the graph after deletion has an independent
(q+2)-set, i.e. its complement has a (q+2)-clique). -/
theorem G5_deletion_critical (hq : Even q) (h6 : 6 ≤ q)
    (u v : ZMod (nV5 q)) (hadj : (G5 q).Adj u v) :
    ¬((G5 q) \ SimpleGraph.fromEdgeSet {s(u, v)})ᶜ.CliqueFree (q + 2) := by
  have hpos : 0 < nV5 q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkey : ((ZMod.val (v - u) : ℕ) : ZMod (nV5 q)) = v - u := ZMod.natCast_zmod_val _
  set k := ZMod.val (v - u) with hkdef
  have hklt : k < nV5 q := ZMod.val_lt _
  have hneg : cyclicNorm (nV5 q) (u - v) = cyclicNorm (nV5 q) (v - u) := by
    rw [show u - v = -(v - u) by ring]
    exact cyclicNorm_neg_rm q _
  have hcn : cyclicNorm (nV5 q) (v - u) = min k (nV5 q - k) := rfl
  simp only [G5, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨-, hor⟩ := hadj
  rw [hneg, hcn] at hor
  set d := min k (nV5 q - k) with hddef
  have hdD : inD5 q d := hor.elim id id
  have hwit : HasWit q d := hasWit_of_inD5 q hq h6 d hdD
  rcases le_total k (nV5 q - k) with hle | hle
  · have hd : d = k := min_eq_left hle
    have hv : v = u + ((d : ℕ) : ZMod (nV5 q)) := by
      rw [hd, hkey]; ring
    rw [hv]
    exact clique_of_hasWit q d u hwit
  · have hd : d = nV5 q - k := min_eq_right hle
    have hu : u = v + ((d : ℕ) : ZMod (nV5 q)) := by
      have : ((d : ℕ) : ZMod (nV5 q)) = u - v := by
        rw [hd, Nat.cast_sub hklt.le, ZMod.natCast_self, hkey]
        ring
      rw [this]; ring
    rw [Sym2.eq_swap, hu]
    exact clique_of_hasWit q d v hwit



end DoublySaturated
