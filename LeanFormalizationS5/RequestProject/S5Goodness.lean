import RequestProject.S5Defs


namespace DoublySaturated


/-! ## Arithmetic reformulations -/

section ArithHelpers

/-- `inD5` with `Even` replaced by a `% 2` statement, so `omega` can use it. -/
lemma inD5_iff (q d : ℕ) : inD5 q d ↔
    (d = q ∨ (d % 2 = 0 ∧ 2 * q - 2 ≤ d ∧ d ≤ 3 * q - 4) ∨
      (4 * q - 3 ≤ d ∧ 2 * d ≤ 11 * q - 8)) := by
  unfold inD5
  simp [Nat.even_iff]

/-- The set `Ĝ` of *edge-gaps*: `g` with `min (g, n-g) ∈ D`, written out
explicitly.  `Ĝ = {q} ∪ E ∪ [4q−3, 7q−4] ∪ {odds 8q−3..9q−5} ∪ {10q−7}`. -/
def bigG (q g : ℕ) : Prop :=
  g = q ∨ (g % 2 = 0 ∧ 2 * q - 2 ≤ g ∧ g ≤ 3 * q - 4) ∨
    (4 * q - 3 ≤ g ∧ g ≤ 7 * q - 4) ∨
    (g % 2 = 1 ∧ 8 * q - 3 ≤ g ∧ g ≤ 9 * q - 5) ∨ g = 10 * q - 7

/-- A *short* gap: `q` or a member of `E`. -/
def isShort (q g : ℕ) : Prop :=
  g = q ∨ (g % 2 = 0 ∧ 2 * q - 2 ≤ g ∧ g ≤ 3 * q - 4)

lemma bigG_iff (q g : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q)
    (hg1 : 1 ≤ g) (hg2 : g ≤ 11 * q - 8) :
    inD5 q (min g (11 * q - 7 - g)) ↔ bigG q g := by
  rw [inD5_iff]
  unfold bigG
  omega

end ArithHelpers


/-! ## The five-gap lemma (K5-freeness, combinatorial core) -/

section GapLemma

/-- Every edge-gap is at least `q`. -/
lemma bigG_ge (q g : ℕ) (h6 : 6 ≤ q) (h : bigG q g) : q ≤ g := by
  unfold bigG at h; omega

/-- Two short gaps whose sum is an edge-gap are either both `q` or both in `E`. -/
lemma short_pair (q s t : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q)
    (hs : isShort q s) (ht : isShort q t) (hst : bigG q (s + t)) :
    (s = q ∧ t = q) ∨ (2 * q - 2 ≤ s ∧ 2 * q - 2 ≤ t) := by
  unfold isShort at hs ht; unfold bigG at hst; omega

/-- The medium-gap case of the five-gap lemma, with the medium gap first. -/
lemma no_five_gaps_med (q m s1 s2 s3 s4 : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q)
    (hm : 4 * q - 3 ≤ m ∧ m ≤ 7 * q - 4)
    (h1 : isShort q s1) (h2 : isShort q s2) (h3 : isShort q s3) (h4 : isShort q s4)
    (hsum : m + s1 + s2 + s3 + s4 = 11 * q - 7)
    (p12 : bigG q (s1 + s2)) (p23 : bigG q (s2 + s3)) (p34 : bigG q (s3 + s4))
    (pm1 : bigG q (m + s1)) : False := by
  have e12 := short_pair q s1 s2 hq h6 h1 h2 p12
  have e23 := short_pair q s2 s3 hq h6 h2 h3 p23
  have e34 := short_pair q s3 s4 hq h6 h3 h4 p34
  unfold isShort at h1 h2 h3 h4
  unfold bigG at pm1
  omega

/-- **The five-gap lemma.**  There is no cyclic sequence of five gaps summing to
`n = 11q − 7` all of whose cyclically-consecutive partial sums are edge-gaps. -/
lemma no_five_gaps (q g0 g1 g2 g3 g4 : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q)
    (hsum : g0 + g1 + g2 + g3 + g4 = 11 * q - 7)
    (b0 : bigG q g0) (b1 : bigG q g1) (b2 : bigG q g2) (b3 : bigG q g3)
    (b4 : bigG q g4)
    (p01 : bigG q (g0 + g1)) (p12 : bigG q (g1 + g2)) (p23 : bigG q (g2 + g3))
    (p34 : bigG q (g3 + g4)) (p40 : bigG q (g4 + g0)) : False := by
  have hsh : ∀ g : ℕ, isShort q g → q ≤ g ∧ g ≤ 3 * q - 4 ∧ g % 2 = 0 := by
    intro g hg; unfold isShort at hg; omega
  have hmed : ∀ g : ℕ, bigG q g → g ≤ 7 * q - 7 → ¬ isShort q g →
      4 * q - 3 ≤ g ∧ g ≤ 7 * q - 4 := by
    intro g hg hle hns; unfold bigG at hg; unfold isShort at hns; omega
  have k0 := bigG_ge q g0 h6 b0
  have k1 := bigG_ge q g1 h6 b1
  have k2 := bigG_ge q g2 h6 b2
  have k3 := bigG_ge q g3 h6 b3
  have k4 := bigG_ge q g4 h6 b4
  have key : ∀ m a b c d : ℕ, bigG q m → isShort q a → isShort q b → isShort q c →
      isShort q d → m + a + b + c + d = 11 * q - 7 → bigG q (a + b) → bigG q (b + c) →
      bigG q (c + d) → bigG q (m + a) → False := by
    intro m a b c d hm ha hb hc hd hsm pab pbc pcd pma
    have ha' := hsh _ ha; have hb' := hsh _ hb
    have hc' := hsh _ hc; have hd' := hsh _ hd
    by_cases hms : isShort q m
    · have hm' := hsh _ hms; omega
    · exact no_five_gaps_med q m a b c d hq h6 (hmed m hm (by omega) hms) ha hb hc hd
        hsm pab pbc pcd pma
  have m0 : ¬ isShort q g0 → 4 * q - 3 ≤ g0 := fun h => (hmed g0 b0 (by omega) h).1
  have m1 : ¬ isShort q g1 → 4 * q - 3 ≤ g1 := fun h => (hmed g1 b1 (by omega) h).1
  have m2 : ¬ isShort q g2 → 4 * q - 3 ≤ g2 := fun h => (hmed g2 b2 (by omega) h).1
  have m3 : ¬ isShort q g3 → 4 * q - 3 ≤ g3 := fun h => (hmed g3 b3 (by omega) h).1
  have m4 : ¬ isShort q g4 → 4 * q - 3 ≤ g4 := fun h => (hmed g4 b4 (by omega) h).1
  rcases em (isShort q g0) with s0 | s0 <;> rcases em (isShort q g1) with s1 | s1 <;>
    rcases em (isShort q g2) with s2 | s2 <;> rcases em (isShort q g3) with s3 | s3 <;>
    rcases em (isShort q g4) with s4 | s4 <;>
  first
    | exact key g0 g1 g2 g3 g4 b0 s1 s2 s3 s4 (by omega) p12 p23 p34 p01
    | exact key g1 g2 g3 g4 g0 b1 s2 s3 s4 s0 (by omega) p23 p34 p40 p12
    | exact key g2 g3 g4 g0 g1 b2 s3 s4 s0 s1 (by omega) p34 p40 p01 p23
    | exact key g3 g4 g0 g1 g2 b3 s4 s0 s1 s2 (by omega) p40 p01 p12 p34
    | exact key g4 g0 g1 g2 g3 b4 s0 s1 s2 s3 (by omega) p01 p12 p23 p40
    | (first | (have := m0 s0) | skip);
      (first | (have := m1 s1) | skip);
      (first | (have := m2 s2) | skip);
      (first | (have := m3 s3) | skip);
      (first | (have := m4 s4) | skip);
      omega

end GapLemma


/-! ## `ZMod` ↔ `ℕ` bridge -/

section ZModBridge

variable (n : ℕ) [NeZero n]

omit [NeZero n] in
lemma val_nat_sub_nat (a b : ℕ) (ha : a < n) (hb : b < n) :
    ((a : ZMod n) - (b : ZMod n)).val = if b ≤ a then a - b else a + n - b := by
  by_cases h : b ≤ a
  · rw [if_pos h]
    have : ((a : ZMod n) - (b : ZMod n) : ZMod n) = (a - b : ℕ) := by
      have : (a : ZMod n) = ((a - b : ℕ) : ZMod n) + (b : ZMod n) := by
        simp [Nat.cast_sub h]
      simp [this]
    rw [this, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg h]
    have hab : a < b := lt_of_not_ge h
    have : ((a : ZMod n) - (b : ZMod n) : ZMod n) = (a + n - b : ℕ) := by
      have : (a : ZMod n) + n = ((a + n : ℕ) : ZMod n) := by simp
      have h1 : ((a : ZMod n) - (b : ZMod n) : ZMod n) = ((a + n : ℕ) : ZMod n) - (b : ZMod n) := by
        simp
      rw [h1]
      have h2 : (a + n : ℕ) - b = a + n - b := rfl
      simp [Nat.cast_sub (by omega : b ≤ a + n)]
    rw [this, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)

lemma cyclicNorm_neg (x : ZMod n) : cyclicNorm n (-x) = cyclicNorm n x := by
  unfold cyclicNorm
  by_cases hx : x = 0
  · simp [hx]
  · rw [ZMod.neg_val]
    simp [hx]
    omega

lemma cast_val (x : ZMod n) : ((x.val : ℕ) : ZMod n) = x := by
  simp [ZMod.natCast_val, ZMod.cast_id]

/-- Cyclic norm of a difference of two naturals below `n`. -/
lemma cyclicNorm_sub_nat (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
    cyclicNorm n ((b : ZMod n) - (a : ZMod n)) = min (b - a) (n - (b - a)) := by
  unfold cyclicNorm
  rw [val_nat_sub_nat n b a hb ha, if_pos (le_of_lt hab)]

end ZModBridge


/-! ## Goodness half: `ω(G5) ≤ 4` and `α(G5) ≤ q + 1`

Complete informal proofs are given in the docstrings; they have been
machine-verified for every even q in [6, 60].  Throughout, q is EVEN and
q ≥ 6, n = 11q − 7 (odd), and the distance set is
D = {q} ∪ E ∪ T with E = {even d : 2q−2 ≤ d ≤ 3q−4}, T = [4q−3, (11q−8)/2].
-/

variable (q : ℕ) [NeZero (nV5 q)]

section CliqueSection

/-- Extract five elements of a `5`-element `Finset ℕ` in increasing order. -/
lemma exists_sorted5 (t : Finset ℕ) (h : t.card = 5) :
    ∃ a b c d e : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      a ∈ t ∧ b ∈ t ∧ c ∈ t ∧ d ∈ t ∧ e ∈ t := by
  let f := Finset.orderEmbOfFin t h
  refine ⟨f 0, f 1, f 2, f 3, f 4, f.strictMono (by decide), f.strictMono (by decide),
    f.strictMono (by decide), f.strictMono (by decide),
    Finset.orderEmbOfFin_mem t h 0, Finset.orderEmbOfFin_mem t h 1,
    Finset.orderEmbOfFin_mem t h 2, Finset.orderEmbOfFin_mem t h 3,
    Finset.orderEmbOfFin_mem t h 4⟩

/-- Adjacency of `G5` in terms of `ZMod.val`s. -/
lemma G5_adj_vals (hq : q % 2 = 0) (h6 : 6 ≤ q) (x y : ZMod (nV5 q))
    (hadj : (G5 q).Adj x y) (hxy : x.val < y.val) :
    bigG q (y.val - x.val) ∧ bigG q (11 * q - 7 - (y.val - x.val)) := by
  have hxv : x.val < 11 * q - 7 := ZMod.val_lt x
  have hyv : y.val < 11 * q - 7 := ZMod.val_lt y
  rw [G5, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hne, h⟩ := hadj
  have key : cyclicNorm (nV5 q) (y - x)
      = min (y.val - x.val) (11 * q - 7 - (y.val - x.val)) := by
    have h1 : y - x = ((y.val : ℕ) : ZMod (nV5 q)) - ((x.val : ℕ) : ZMod (nV5 q)) := by
      rw [cast_val, cast_val]
    rw [h1]
    exact cyclicNorm_sub_nat (nV5 q) x.val y.val hxv hyv hxy
  have key2 : cyclicNorm (nV5 q) (x - y) = cyclicNorm (nV5 q) (y - x) := by
    have : x - y = -(y - x) := by ring
    rw [this, cyclicNorm_neg]
  have hd : inD5 q (min (y.val - x.val) (11 * q - 7 - (y.val - x.val))) := by
    rcases h with h | h
    · rw [key2, key] at h; exact h
    · rw [key] at h; exact h
  refine ⟨?_, ?_⟩
  · rw [← bigG_iff q _ hq h6 (by omega) (by omega)]; exact hd
  · rw [← bigG_iff q _ hq h6 (by omega) (by omega)]
    have hrw : min (11 * q - 7 - (y.val - x.val))
        (11 * q - 7 - (11 * q - 7 - (y.val - x.val)))
        = min (y.val - x.val) (11 * q - 7 - (y.val - x.val)) := by omega
    rw [hrw]; exact hd

end CliqueSection

/-- **K5-freeness.**

Informal proof (verified computationally for even q = 6..60).  Work with
*gaps*: for a k-clique on the circle ℤ/n, list its vertices in cyclic order
and let g_1, ..., g_k ∈ (0, n) be the consecutive arc lengths; then
Σ g_i = n, every g_i is an *edge-gap* (min(g, n−g) ∈ D), and every sum of
cyclically-consecutive gaps is an edge-gap.  The set of edge-gaps is

  Ĝ = {q} ∪ {evens 2q−2..3q−4} ∪ [4q−3, 7q−4] ∪ {odds 8q−3..9q−5} ∪ {10q−7}
      (symmetric under g ↦ n−g; the middle interval is T ∪ (n−T), contiguous
       because n − ⌊n/2⌋ = ⌊n/2⌋ + 1).

Classify gaps: short S = {q} ∪ E (all EVEN, since q is even), medium
M = [4q−3, 7q−4], long L1 = {odds 8q−3..9q−5}, huge L2 = {10q−7}.
Suppose five gaps g_1..g_5 ∈ Ĝ sum to n = 11q − 7 (odd).

1. No gap equals 10q−7: the other four would sum to q, but each is ≥ q.
2. Size counting: two mediums + three shorts ≥ (8q−6) + 3q = 11q−6 = n+1 > n;
   L1 + M ≥ 12q−6 > n; two L1 ≥ 16q−6 > n.  So the multiset is one of
   (a) five shorts, (b) one long + four shorts, (c) one medium + four shorts.
3. Case (a): five even numbers cannot sum to the odd n.
4. Case (b): four shorts sum to n − L1 ∈ [2q−2, 3q−4], but four shorts sum
   ≥ 4q.  Contradiction.
5. Case (c): the four shorts sum to n − M ∈ [4q−3, 7q−4]; the sum is even so
   the medium gap M is odd.  Write the cyclic order as (M, s1, s2, s3, s4).
   The three internal pair-sums s_i + s_{i+1} must lie in Ĝ.  Sums of two
   shorts are even and lie in [2q, 6q−8]; even members of Ĝ there are E
   (≤ 3q−4) and the evens of [4q−2, 6q−8].  Now:
     q + q = 2q ∈ E: allowed;
     q + e (e ∈ E) ∈ [3q−2, 4q−4]: a hole of Ĝ — FORBIDDEN;
     e + e' ∈ [4q−4, 6q−8]: allowed iff ≥ 4q−2, i.e. not both = 2q−2.
   Hence in the path s1–s2–s3–s4 no q-gap neighbours an E-gap, so the four
   shorts are all-q or all-E.
     All-E: sum ≥ 4(2q−2) = 8q−8 > 7q−4 (q > 4).  Contradiction.
     All-q: sum 4q, so M = 7q−7 (odd, in range).  But the boundary pair-sums
     (M, s1) and (s4, M) equal 8q−7, which is odd and lies in the hole
     (7q−4, 8q−3) of Ĝ — FORBIDDEN.
   So no K5 exists. ∎

Formalization route: prove the "gap decomposition" bridge (any 5-clique in a
circulant yields such gaps — sort the five vertices by `ZMod.val` after
translating one to 0), then the above is linear arithmetic + parity casework
(`omega` handles each case once set up). -/
theorem G5_cliqueFree (hq : Even q) (h6 : 6 ≤ q) :
    (G5 q).CliqueFree 5 := by
  classical
  have hqe : q % 2 = 0 := Nat.even_iff.mp hq
  intro s hs
  have hcard : s.card = 5 := hs.2
  have hclique := hs.1
  have htcard : (s.image ZMod.val).card = 5 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]; exact hcard
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, ha, hb, hc, hd, he⟩ :=
    exists_sorted5 (s.image ZMod.val) htcard
  have getx : ∀ v ∈ s.image ZMod.val, ∃ x ∈ s, x.val = v := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    exact ⟨x, hx, hxv⟩
  obtain ⟨xa, hxa, rfl⟩ := getx a ha
  obtain ⟨xb, hxb, rfl⟩ := getx b hb
  obtain ⟨xc, hxc, rfl⟩ := getx c hc
  obtain ⟨xd, hxd, rfl⟩ := getx d hd
  obtain ⟨xe, hxe, rfl⟩ := getx e he
  have pair : ∀ x ∈ s, ∀ y ∈ s, x.val < y.val →
      bigG q (y.val - x.val) ∧ bigG q (11 * q - 7 - (y.val - x.val)) := by
    intro x hx y hy hlt
    refine G5_adj_vals q hqe h6 x y (hclique hx hy ?_) hlt
    intro hxy; rw [hxy] at hlt; omega
  have hev : xe.val < 11 * q - 7 := ZMod.val_lt xe
  have Pab := pair xa hxa xb hxb hab
  have Pbc := pair xb hxb xc hxc hbc
  have Pcd := pair xc hxc xd hxd hcd
  have Pde := pair xd hxd xe hxe hde
  have Pac := pair xa hxa xc hxc (by omega)
  have Pbd := pair xb hxb xd hxd (by omega)
  have Pce := pair xc hxc xe hxe (by omega)
  have Pad := pair xa hxa xd hxd (by omega)
  have Pae := pair xa hxa xe hxe (by omega)
  have Pbe := pair xb hxb xe hxe (by omega)
  refine no_five_gaps q (xb.val - xa.val) (xc.val - xb.val) (xd.val - xc.val)
    (xe.val - xd.val) (11 * q - 7 - (xe.val - xa.val)) hqe h6 (by omega)
    Pab.1 Pbc.1 Pcd.1 Pde.1 Pae.2 ?_ ?_ ?_ ?_ ?_
  · have h : (xb.val - xa.val) + (xc.val - xb.val) = xc.val - xa.val := by omega
    rw [h]; exact Pac.1
  · have h : (xc.val - xb.val) + (xd.val - xc.val) = xd.val - xb.val := by omega
    rw [h]; exact Pbd.1
  · have h : (xd.val - xc.val) + (xe.val - xd.val) = xe.val - xc.val := by omega
    rw [h]; exact Pce.1
  · have h : (xe.val - xd.val) + (11 * q - 7 - (xe.val - xa.val))
        = 11 * q - 7 - (xd.val - xa.val) := by omega
    rw [h]; exact Pad.2
  · have h : (11 * q - 7 - (xe.val - xa.val)) + (xb.val - xa.val)
        = 11 * q - 7 - (xe.val - xb.val) := by omega
    rw [h]; exact Pbe.2


/-! ## The Window Lemma -/

section WindowSection

/-- Core: a set with all differences avoiding `{m} ∪ [2m−1, 3m−2]`, of span at
most `2m−2`, has at most `m` elements. -/
lemma window_small_span (m : ℕ) (hm : 3 ≤ m) (Y : Finset ℕ) (p : ℕ)
    (hlb : ∀ y ∈ Y, p ≤ y) (hub : ∀ y ∈ Y, y ≤ p + 2 * m - 2)
    (hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y < z → z - y ≠ m) :
    Y.card ≤ m := by
  classical
  have key : Y.card ≤ (Finset.Icc p (p + m - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun y => if y ≤ p + m - 1 then y else y - m)
    · intro y hy
      have h1 := hlb y hy
      have h2 := hub y hy
      simp only [Finset.coe_Icc, Set.mem_Icc]
      split_ifs with h <;> omega
    · intro x hx y hy hxy
      have h1 := hlb x (by simpa using hx)
      have h2 := hub x (by simpa using hx)
      have h3 := hlb y (by simpa using hy)
      have h4 := hub y (by simpa using hy)
      simp only at hxy
      rcases lt_trichotomy x y with h | h | h
      · exfalso
        have := hdiff x (by simpa using hx) y (by simpa using hy) h
        split_ifs at hxy <;> omega
      · exact h
      · exfalso
        have := hdiff y (by simpa using hy) x (by simpa using hx) h
        split_ifs at hxy <;> omega
  have := Nat.card_Icc p (p + m - 1)
  omega

/-- Cardinality bound from containment in an interval. -/
lemma card_le_of_Icc (Y : Finset ℕ) (a b : ℕ) (h : ∀ y ∈ Y, a ≤ y ∧ y ≤ b) :
    Y.card ≤ b + 1 - a := by
  have hsub : Y ⊆ Finset.Icc a b := fun y hy => Finset.mem_Icc.2 (h y hy)
  simpa [Nat.card_Icc] using Finset.card_le_card hsub

/-- Two blocks inside `[p, z]`, separated by at least `s`. -/
lemma card_two_block (P R : Finset ℕ) (p z s : ℕ) (hpz : p ≤ z)
    (hP : ∀ y ∈ P, p ≤ y ∧ y + s ≤ z) (hR : ∀ y ∈ R, p + s ≤ y ∧ y ≤ z)
    (hcross : ∀ y ∈ P, ∀ w ∈ R, y + s ≤ w) :
    P.card + R.card ≤ z - p + 2 - s := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · have h := card_le_of_Icc R (p + s) z (fun y hy => hR y hy)
    simp only [Finset.card_empty, zero_add]
    omega
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · obtain ⟨y0, hy0⟩ := hPne
    have hy0' := hP y0 hy0
    have h := card_le_of_Icc P p (z - s)
      (fun y hy => ⟨(hP y hy).1, by have := (hP y hy).2; omega⟩)
    simp only [Finset.card_empty, add_zero]
    omega
  have haP := P.max'_mem hPne
  have hbR := R.min'_mem hRne
  have h1 := card_le_of_Icc P p (P.max' hPne)
    (fun y hy => ⟨(hP y hy).1, P.le_max' y hy⟩)
  have h2 := card_le_of_Icc R (R.min' hRne) z
    (fun y hy => ⟨R.min'_le y hy, (hR y hy).2⟩)
  have h3 := hcross _ haP _ hbR
  have h4 := (hP _ haP).1
  have h5 := (hR _ hbR).2
  omega

/-- The main span-based window bound.  Taking `d = 4m−3` gives `card ≤ m`,
taking `d = 4m−2` gives `card ≤ m+1`. -/
lemma window_core_gen (m d : ℕ) (hm : 3 ≤ m) (hd : d ≤ 4 * m - 2) (Y : Finset ℕ)
    (hub : ∀ y ∈ Y, y ≤ d)
    (hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y < z →
      z - y ≠ m ∧ ¬(2 * m - 1 ≤ z - y ∧ z - y ≤ 3 * m - 2)) :
    2 * Y.card ≤ 2 * m + 1 + (d - (4 * m - 3)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpY := Y.min'_mem hne
  have hzY := Y.max'_mem hne
  set p := Y.min' hne with hpdef
  set z := Y.max' hne with hzdef
  have hp : ∀ y ∈ Y, p ≤ y := fun y hy => Y.min'_le y hy
  have hz : ∀ y ∈ Y, y ≤ z := fun y hy => Y.le_max' y hy
  have hpz : p ≤ z := hp z hzY
  have hzd : z ≤ d := hub z hzY
  have hspan : z - p ≤ 2 * m - 2 ∨ 3 * m - 1 ≤ z - p := by
    rcases eq_or_lt_of_le hpz with h | h
    · left; omega
    · have := (hdiff p hpY z hzY h).2; omega
  rcases hspan with hsm | hbig
  · have := window_small_span m hm Y p hp (by intro y hy; have := hz y hy; omega)
      (fun y hy w hw hlt => (hdiff y hy w hw hlt).1)
    omega
  · classical
    set P := Y.filter (fun y => y + (3 * m - 1) ≤ z) with hPdef
    set R := Y.filter (fun y => p + (3 * m - 1) ≤ y) with hRdef
    set Q := Y.filter (fun y => ¬ (y + (3 * m - 1) ≤ z) ∧ ¬ (p + (3 * m - 1) ≤ y))
      with hQdef
    have hcov : Y.card ≤ P.card + Q.card + R.card := by
      have hsub : Y ⊆ (P ∪ Q) ∪ R := by
        intro y hy
        simp only [hPdef, hQdef, hRdef, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : y + (3 * m - 1) ≤ z
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · by_cases h2 : p + (3 * m - 1) ≤ y
          · exact Or.inr ⟨hy, h2⟩
          · exact Or.inl (Or.inr ⟨hy, h1, h2⟩)
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_union_le (P ∪ Q) R
      have c3 := Finset.card_union_le P Q
      omega
    have hQb : Q.card ≤ 4 * m - 3 - (z - p) := by
      have : ∀ y ∈ Q, z - (2 * m - 2) ≤ y ∧ y ≤ p + (2 * m - 2) := by
        intro y hy
        rw [hQdef, Finset.mem_filter] at hy
        obtain ⟨hyY, h1, h2⟩ := hy
        have hyz := hz y hyY
        have hpy := hp y hyY
        have e1 : z - y ≤ 2 * m - 2 := by
          rcases eq_or_lt_of_le hyz with h | h
          · omega
          · have := (hdiff y hyY z hzY h).2; omega
        have e2 : y - p ≤ 2 * m - 2 := by
          rcases eq_or_lt_of_le hpy with h | h
          · omega
          · have := (hdiff p hpY y hyY h).2; omega
        omega
      have := card_le_of_Icc Q (z - (2 * m - 2)) (p + (2 * m - 2)) this
      omega
    have hPRb : P.card + R.card ≤ (z - p) + 2 - (3 * m - 1) := by
      refine card_two_block P R p z (3 * m - 1) hpz ?_ ?_ ?_
      · intro y hy
        rw [hPdef, Finset.mem_filter] at hy
        exact ⟨hp y hy.1, hy.2⟩
      · intro y hy
        rw [hRdef, Finset.mem_filter] at hy
        exact ⟨hy.2, hz y hy.1⟩
      · intro y hy w hw
        rw [hPdef, Finset.mem_filter] at hy
        rw [hRdef, Finset.mem_filter] at hw
        have hpy := hp y hy.1
        have hwz := hz w hw.1
        have hlt : y < w := by omega
        have := (hdiff y hy.1 w hw.1 hlt).2
        omega
    omega

/-- Core window bound, span version: span `≤ 4m−3` gives `≤ m`. -/
lemma window_core_odd (m : ℕ) (hm : 3 ≤ m) (Y : Finset ℕ)
    (hub : ∀ y ∈ Y, y ≤ 4 * m - 3)
    (hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y < z →
      z - y ≠ m ∧ ¬(2 * m - 1 ≤ z - y ∧ z - y ≤ 3 * m - 2)) :
    Y.card ≤ m := by
  have := window_core_gen m (4 * m - 3) hm (by omega) Y hub hdiff
  omega

/-- Core window bound, span version: span `≤ 4m−2` gives `≤ m+1`. -/
lemma window_core_even (m : ℕ) (hm : 3 ≤ m) (Y : Finset ℕ)
    (hub : ∀ y ∈ Y, y ≤ 4 * m - 2)
    (hdiff : ∀ y ∈ Y, ∀ z ∈ Y, y < z →
      z - y ≠ m ∧ ¬(2 * m - 1 ≤ z - y ∧ z - y ≤ 3 * m - 2)) :
    Y.card ≤ m + 1 := by
  have := window_core_gen m (4 * m - 2) hm (by omega) Y hub hdiff
  omega

/-- One parity class of the window, after halving. -/
lemma window_parity_class (m : ℕ) (hm : 3 ≤ m) (A : Finset ℕ) (r : ℕ) (hr : r < 2)
    (hpar : ∀ x ∈ A, x % 2 = r) (hub : ∀ x ∈ A, x ≤ 8 * m - 4)
    (hdiff : ∀ x ∈ A, ∀ y ∈ A, x < y →
      y - x ≠ 2 * m ∧ ¬(4 * m - 2 ≤ y - x ∧ y - x ≤ 6 * m - 4)) :
    A.card ≤ m + (1 - r) := by
  classical
  set Y := A.image (fun x => x / 2) with hY
  have hinj : Set.InjOn (fun x => x / 2) (A : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hpar x hx
    have h2 := hpar y hy
    simp only at hxy
    omega
  have hcard : Y.card = A.card := Finset.card_image_of_injOn hinj
  have hYub : ∀ y ∈ Y, y ≤ 4 * m - 2 - r := by
    intro y hy
    rw [hY, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hub x hx
    have := hpar x hx
    omega
  have hYdiff : ∀ y ∈ Y, ∀ z ∈ Y, y < z →
      z - y ≠ m ∧ ¬(2 * m - 1 ≤ z - y ∧ z - y ≤ 3 * m - 2) := by
    intro y hy z hz hlt
    rw [hY, Finset.mem_image] at hy hz
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, rfl⟩ := hz
    have hx2 := hpar x hx
    have hw2 := hpar w hw
    have hxw : x < w := by omega
    have := hdiff x hx w hw hxw
    omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · have := window_core_even m hm Y (by intro y hy; have := hYub y hy; omega) hYdiff
    omega
  · have := window_core_odd m hm Y (by intro y hy; have := hYub y hy; omega) hYdiff
    omega

end WindowSection

/-- **The Window Lemma** (pure finite combinatorics, no graphs).

For even q ≥ 6, any A ⊆ [0, 4q−4] with no two elements differing by q or by
an even number in [2q−2, 3q−4] has |A| ≤ q + 1, and this is sharp
({0} ∪ [3q−3, 4q−4] attains it).

Informal proof (verified computationally for q = 6..40, including the parity
split (m+1, m) and the extremal-set classification).  Write x = rq + c with
row r ∈ {0,1,2,3} and column c ∈ [0, q−1] (row 3 exists only for c ≤ q−4).
Since q and every element of E are even, every forbidden difference preserves
column parity, so the conflict graph splits into an even-column part and an
odd-column part and α adds.  Index each parity class by j = 0..m−1 where
m = q/2 (column 2j resp. 2j+1); let A_r ⊆ [0, m−1] be the indices occupied in
row r.  Row 3 is available for j ≤ m−2 in the even class but only j ≤ m−3 in
the odd class (column q−2 is even; q−3 is odd and > q−4) — this asymmetry is
the whole "+1".

The formal proof below follows the same parity split but replaces the
row/column case analysis by a shorter span argument: after halving, each parity
class becomes a set `Y` of integers whose differences avoid `{m} ∪ [2m−1, 3m−2]`,
living in `[0, 4m−2]` (even class) resp. `[0, 4m−3]` (odd class).  If the span
of `Y` is `≤ 2m−2` the only constraint is "no difference m", giving `|Y| ≤ m`
(`window_small_span`).  Otherwise the span `D` is `≥ 3m−1`, and `Y` splits into
`P` (elements at distance `≥ 3m−1` below the maximum), `R` (elements at distance
`≥ 3m−1` above the minimum) and the rest `Q`; every `P`–`R` pair is at distance
`≥ 3m−1`, so `|P| + |R| ≤ D − 3m + 3`, while `Q` sits in an interval of length
`4m−3−D`.  Hence `|Y| ≤ m` unless `D = 4m−2`, in which case `|Y| ≤ m+1`.
Even class ≤ m+1, odd class ≤ m; α(window) ≤ (m+1) + m = q+1. ∎ -/
theorem window_lemma (hq : Even q) (h6 : 6 ≤ q) (A : Finset ℕ)
    (hub : ∀ x ∈ A, x ≤ 4 * q - 4)
    (hdiff : ∀ x ∈ A, ∀ y ∈ A, x < y →
      y - x ≠ q ∧ ¬(Even (y - x) ∧ 2 * q - 2 ≤ y - x ∧ y - x ≤ 3 * q - 4)) :
    A.card ≤ q + 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := ⟨q / 2, by rw [Nat.even_iff] at hq; omega⟩
  have hm : 3 ≤ m := by omega
  have hdiff' : ∀ r, ∀ x ∈ A.filter (fun x => x % 2 = r),
      ∀ y ∈ A.filter (fun x => x % 2 = r), x < y →
      y - x ≠ 2 * m ∧ ¬(4 * m - 2 ≤ y - x ∧ y - x ≤ 6 * m - 4) := by
    intro r x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have h := hdiff x hx.1 y hy.1 hxy
    rw [Nat.even_iff] at h
    omega
  have h0 := window_parity_class m hm (A.filter (fun x => x % 2 = 0)) 0 (by omega)
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun x hx => by have := hub x (Finset.mem_filter.1 hx).1; omega)
    (hdiff' 0)
  have h1 := window_parity_class m hm (A.filter (fun x => x % 2 = 1)) 1 (by omega)
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun x hx => by have := hub x (Finset.mem_filter.1 hx).1; omega)
    (hdiff' 1)
  have hsplit : A.card = (A.filter (fun x => x % 2 = 0)).card
      + (A.filter (fun x => x % 2 = 1)).card := by
    have hdisj : Disjoint (A.filter (fun x => x % 2 = 0)) (A.filter (fun x => x % 2 = 1)) :=
      Finset.disjoint_left.2 (fun a ha hb => by
        simp only [Finset.mem_filter] at ha hb; omega)
    have hunion : A.filter (fun x => x % 2 = 0) ∪ A.filter (fun x => x % 2 = 1) = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : x % 2 = 0
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, by omega⟩
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj]
  omega


/-! ## Independence bound -/

section IndepSection

/-- Non-adjacency at the level of natural-number representatives. -/
def NonAdjVals (q : ℕ) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → ¬ inD5 q (min (y - x) (11 * q - 7 - (y - x)))

omit [NeZero (nV5 q)] in
/-- Every circular distance realised inside a non-adjacent set is `≤ 4q − 4`. -/
lemma indep_dist_le (hq : Even q) (h6 : 6 ≤ q) (T : Finset ℕ)
    (hlt : ∀ x ∈ T, x < 11 * q - 7) (hT : NonAdjVals q T)
    (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hxy : x < y) :
    y - x ≤ 4 * q - 4 ∨ 11 * q - 7 - (y - x) ≤ 4 * q - 4 := by
  have h := hT x hx y hy hxy
  rw [inD5_iff] at h
  push_neg at h
  have hqe : q % 2 = 0 := Nat.even_iff.mp hq
  have h1 := hlt x hx
  have h2 := hlt y hy
  omega

/-- Case A: the whole set lives in the window `[0, 4q−4]`. -/
lemma indep_caseA (hq : Even q) (h6 : 6 ≤ q) (T : Finset ℕ)
    (hub : ∀ x ∈ T, x ≤ 4 * q - 4) (hT : NonAdjVals q T) :
    T.card ≤ q + 1 := by
  refine window_lemma q hq h6 T hub ?_
  intro x hx y hy hxy
  have h := hT x hx y hy hxy
  rw [inD5_iff] at h
  push_neg at h
  have hqe : q % 2 = 0 := Nat.even_iff.mp hq
  have h1 := hub x hx
  have h2 := hub y hy
  rw [Nat.even_iff]
  omega

omit [NeZero (nV5 q)] in
/-- Every element is within circular distance `4q−4` of `0`. -/
lemma indep_split (hq : Even q) (h6 : 6 ≤ q) (T : Finset ℕ)
    (hlt : ∀ x ∈ T, x < 11 * q - 7) (h0 : 0 ∈ T) (hT : NonAdjVals q T)
    (x : ℕ) (hx : x ∈ T) : x ≤ 4 * q - 4 ∨ 7 * q - 3 ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · left; omega
  have := indep_dist_le q hq h6 T hlt hT 0 h0 x hx hpos
  omega

omit [NeZero (nV5 q)] in
/-- Case B: the set has an element in the far block, and the maximum is at most
`8q − 8`.  Then it has at most `q − 2` elements. -/
lemma indep_caseB (hq : Even q) (h6 : 6 ≤ q) (T : Finset ℕ)
    (hlt : ∀ x ∈ T, x < 11 * q - 7) (h0 : 0 ∈ T) (hT : NonAdjVals q T)
    (d : ℕ) (hdT : d ∈ T) (hd1 : 7 * q - 3 ≤ d) (hd2 : d ≤ 8 * q - 8)
    (hdmax : ∀ x ∈ T, x ≤ d) :
    T.card ≤ q - 2 := by
  classical
  set B := T.filter (fun x => 7 * q - 3 ≤ x) with hBdef
  have hBne : B.Nonempty := ⟨d, Finset.mem_filter.2 ⟨hdT, hd1⟩⟩
  set b := B.min' hBne with hbdef
  have hbB : b ∈ B := B.min'_mem hBne
  have hbT : b ∈ T := (Finset.mem_filter.1 hbB).1
  have hb1 : 7 * q - 3 ≤ b := (Finset.mem_filter.1 hbB).2
  have hbd : b ≤ d := hdmax b hbT
  have hsub : T ⊆ (Finset.Icc 0 (b - (7 * q - 3)) ∪
      Finset.Icc (3 * q + 1 + (d - (7 * q - 3))) (4 * q - 4)) ∪ Finset.Icc b d := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc]
    rcases indep_split q hq h6 T hlt h0 hT x hx with hlow | hhigh
    · have hxb : x < b := by omega
      have hxd : x < d := by omega
      have e1 := indep_dist_le q hq h6 T hlt hT x hx b hbT hxb
      have e2 := indep_dist_le q hq h6 T hlt hT x hx d hdT hxd
      have hxlt := hlt x hx
      omega
    · right
      exact ⟨B.min'_le x (Finset.mem_filter.2 ⟨hx, hhigh⟩), hdmax x hx⟩
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le (Finset.Icc 0 (b - (7 * q - 3)) ∪
      Finset.Icc (3 * q + 1 + (d - (7 * q - 3))) (4 * q - 4)) (Finset.Icc b d)
  have c3 := Finset.card_union_le (Finset.Icc 0 (b - (7 * q - 3)))
      (Finset.Icc (3 * q + 1 + (d - (7 * q - 3))) (4 * q - 4))
  simp only [Nat.card_Icc] at c1 c2 c3
  omega

end IndepSection


section IndepBridge

/-- The `ZMod.val`s of `S`, translated so that `c` sits at `0`. -/
def shiftVals (S : Finset (ZMod (nV5 q))) (c : ZMod (nV5 q)) : Finset ℕ :=
  S.image (fun x => (x - c).val)

lemma shiftVals_card (S : Finset (ZMod (nV5 q))) (c : ZMod (nV5 q)) :
    (shiftVals q S c).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro x _ y _ hxy
  have := ZMod.val_injective (nV5 q) hxy
  simpa using sub_left_injective this

lemma shiftVals_lt (S : Finset (ZMod (nV5 q))) (c : ZMod (nV5 q)) :
    ∀ x ∈ shiftVals q S c, x < 11 * q - 7 := by
  intro x hx
  rw [shiftVals, Finset.mem_image] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact ZMod.val_lt _

omit [NeZero (nV5 q)] in
lemma shiftVals_zero_mem (S : Finset (ZMod (nV5 q))) (c : ZMod (nV5 q)) (hc : c ∈ S) :
    0 ∈ shiftVals q S c := by
  rw [shiftVals, Finset.mem_image]
  exact ⟨c, hc, by simp⟩

lemma shiftVals_nonadj (S : Finset (ZMod (nV5 q)))
    (c : ZMod (nV5 q))
    (hindep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (G5 q).Adj x y) :
    NonAdjVals q (shiftVals q S c) := by
  intro u hu v hv huv
  rw [shiftVals, Finset.mem_image] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  have hne : x ≠ y := by rintro rfl; omega
  intro hin
  refine hindep x hx y hy hne ?_
  rw [G5, SimpleGraph.fromRel_adj]
  refine ⟨hne, Or.inr ?_⟩
  have key : cyclicNorm (nV5 q) (y - x)
      = min ((y - c).val - (x - c).val) (11 * q - 7 - ((y - c).val - (x - c).val)) := by
    have h1 : y - x = (((y - c).val : ℕ) : ZMod (nV5 q)) - (((x - c).val : ℕ) : ZMod (nV5 q)) := by
      rw [cast_val, cast_val]; ring
    rw [h1]
    exact cyclicNorm_sub_nat (nV5 q) (x - c).val (y - c).val (ZMod.val_lt _) (ZMod.val_lt _) huv
  rw [key]
  exact hin

lemma shiftVals_base_mem (S : Finset (ZMod (nV5 q))) (c : ZMod (nV5 q)) (b : ℕ)
    (hb : b ∈ shiftVals q S c) : c + (b : ZMod (nV5 q)) ∈ S := by
  rw [shiftVals, Finset.mem_image] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  rwa [cast_val, add_sub_cancel]

end IndepBridge

/-- **Independence bound α(G5) ≤ q + 1**, i.e. no independent set of size q+2.

Informal proof (machine-verified q = 6..60).  Every non-distance is ≤ 4q−4
(the top interval T reaches ⌊n/2⌋), so in an independent set all pairwise
circular distances are ≤ dmax := 4q−4.  Let S be independent, |S| ≥ 2;
translate so that min S = 0 and let δ = max S (as values in [0, n−1]).
Every x ∈ S has circular distance ≤ dmax from 0, so x ≤ 4q−4 or
x ≥ n − (4q−4) = 7q−3; the same for δ − x.  Two cases:

Case A: δ ≤ 4q−4.  Then S ⊆ [0, 4q−4], all internal differences are
< ⌊n/2⌋, and the forbidden differences are exactly D ∩ [1, 4q−4] = {q} ∪ E.
Apply `window_lemma`: |S| ≤ q + 1.

Case B: δ ∈ [7q−3, 8q−8].  Put u = δ − (7q−3) ∈ [0, q−5].  Intersecting the
constraints "x ≤ 4q−4 or x ≥ 7q−3" and "δ−x ≤ 4q−4 or δ−x ≥ 7q−3" leaves
exactly three blocks:
  B1 = [0, u],  B2 = [3q+1+u, 4q−4],  B3 = [7q−3, 7q−3+u],
with |B1| = |B3| = u+1, |B2| = q−4−u; and the minimum b0 of the far block
forces B1 ⊆ [0, b0−(7q−3)], so |S| ≤ (u+2) + (q−4−u) = q−2 < q+1. ∎

The translation is chosen to minimise the largest value of the translated set
(equivalently, to put the largest circular gap immediately before 0); this is
exactly what forces δ ≤ 8q−8 in Case B.

(The bound q−2 in Case B is exactly attained at every q tested, so the case
split is genuinely needed; a one-arc argument is FALSE here since
n < 3·dmax.) -/
theorem G5_no_indep (hq : Even q) (h6 : 6 ≤ q) :
    (G5 q)ᶜ.CliqueFree (q + 2) := by
  classical
  intro S hS
  have hcard : S.card = q + 2 := hS.2
  have hSne : S.Nonempty := by rw [← Finset.card_pos, hcard]; omega
  have hindep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (G5 q).Adj x y := by
    intro x hx y hy hxy
    have h := hS.1 hx hy hxy
    rw [SimpleGraph.compl_adj] at h
    exact h.2
  obtain ⟨c, hcS, hcmin⟩ :=
    S.exists_min_image (fun c => (shiftVals q S c).sup id) hSne
  set T := shiftVals q S c with hTdef
  have hTcard : T.card = q + 2 := by rw [hTdef, shiftVals_card]; exact hcard
  have hTlt := shiftVals_lt q S c
  have hT0 := shiftVals_zero_mem q S c hcS
  have hTna := shiftVals_nonadj q S c hindep
  have hTne : T.Nonempty := ⟨0, hT0⟩
  set dd := T.max' hTne with hdddef
  have hdT : dd ∈ T := T.max'_mem hTne
  have hdmax : ∀ x ∈ T, x ≤ dd := fun x hx => T.le_max' x hx
  by_cases hA : dd ≤ 4 * q - 4
  · have := indep_caseA q hq h6 T (fun x hx => le_trans (hdmax x hx) hA) hTna
    omega
  · have hd1 : 7 * q - 3 ≤ dd := by
      rcases indep_split q hq h6 T hTlt hT0 hTna dd hdT with h | h
      · omega
      · exact h
    have hd2 : dd ≤ 8 * q - 8 := by
      set B := T.filter (fun x => 7 * q - 3 ≤ x) with hBdef
      have hBne : B.Nonempty := ⟨dd, Finset.mem_filter.2 ⟨hdT, hd1⟩⟩
      set b := B.min' hBne with hbdef
      have hbB : b ∈ B := B.min'_mem hBne
      have hbT : b ∈ T := (Finset.mem_filter.1 hbB).1
      have hb1 : 7 * q - 3 ≤ b := (Finset.mem_filter.1 hbB).2
      have hc'S := shiftVals_base_mem q S c b hbT
      have hle := hcmin _ hc'S
      have hbound : (shiftVals q S (c + (b : ZMod (nV5 q)))).sup id ≤ 8 * q - 8 := by
        apply Finset.sup_le
        intro y hy
        rw [shiftVals, Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        set w := (x - c).val with hwdef
        have hwT : w ∈ T := by
          rw [hTdef, shiftVals, Finset.mem_image]; exact ⟨x, hx, rfl⟩
        have hwlt := hTlt w hwT
        have hwmax := hdmax w hwT
        have hval : (x - (c + (b : ZMod (nV5 q)))).val
            = if b ≤ w then w - b else w + (11 * q - 7) - b := by
          have hxc : x - (c + (b : ZMod (nV5 q))) = (w : ZMod (nV5 q)) - (b : ZMod (nV5 q)) := by
            rw [hwdef, cast_val]; ring
          rw [hxc]
          have := val_nat_sub_nat (nV5 q) w b (by simpa using hwlt) (by simpa using hTlt b hbT)
          simpa using this
        simp only [id, hval]
        have hsplit := indep_split q hq h6 T hTlt hT0 hTna w hwT
        have hbmin : ∀ x ∈ T, 7 * q - 3 ≤ x → b ≤ x := fun x hx hx2 =>
          B.min'_le x (Finset.mem_filter.2 ⟨hx, hx2⟩)
        have := hbmin w hwT
        split_ifs with hbw
        · omega
        · have : w ≤ 4 * q - 4 := by
            rcases hsplit with h | h
            · exact h
            · exact absurd (hbmin w hwT h) hbw
          omega
      have hdle : dd ≤ T.sup id := Finset.le_sup (f := id) hdT
      omega
    have := indep_caseB q hq h6 T hTlt hT0 hTna dd hdT hd1 hd2 hdmax
    omega

/-- Goodness: `G5 q` is R(5, q+2)-good. -/
theorem G5_isRST (hq : Even q) (h6 : 6 ≤ q) : IsRST (G5 q) 5 (q + 2) :=
  ⟨G5_cliqueFree q hq h6, G5_no_indep q hq h6⟩



end DoublySaturated
