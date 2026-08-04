import RequestProject.S5Defs

set_option maxHeartbeats 1600000

namespace DoublySaturated


/-! ## Auxiliary arithmetic layer

All witnesses below are given by natural numbers in `[0, n)` representing
residues; `adist a b` is `|a - b|` as a natural number and `cdist q a b` is
the cyclic distance between the residues `a` and `b` modulo `n = 11q - 7`.
`link q a b` records that the residues `a` and `b` are distinct and adjacent
in `G5 q`; the two transport lemmas `G5_adj_add` and `G5_adj_sub` turn a
`link` into an actual adjacency of the translated (resp. reflected) pair.
-/

section Aux

/-- `|a - b|` computed with truncated natural subtraction. -/
def adist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Cyclic distance between the residues `a` and `b` modulo `n = 11q - 7`. -/
def cdist (q a b : ℕ) : ℕ := min (adist a b) (nV5 q - adist a b)

/-- `a` and `b` are distinct residues in `[0, n)` at a distance belonging to
the distance set: they are adjacent in `G5 q`. -/
def link (q a b : ℕ) : Prop :=
  a ≠ b ∧ a < nV5 q ∧ b < nV5 q ∧ inD5 q (cdist q a b)

variable (q : ℕ) [NeZero (nV5 q)]

lemma cyclicNorm_natCast (k : ℕ) (hk : k < nV5 q) :
    cyclicNorm (nV5 q) ((k : ZMod (nV5 q))) = min k (nV5 q - k) := by
  simp [cyclicNorm, ZMod.val_cast_of_lt hk]

/-- Basic adjacency criterion: if `x - y` is the residue of `k` with
`0 < k < n` and `min k (n - k)` is a distance, then `x` and `y` are adjacent. -/
lemma G5_adj_core (x y : ZMod (nV5 q)) (k : ℕ) (hk0 : 0 < k) (hkn : k < nV5 q)
    (hxy : x - y = (k : ZMod (nV5 q)))
    (hin : inD5 q (min k (nV5 q - k))) : (G5 q).Adj x y := by
  have hne : x ≠ y := by
    intro h
    rw [h, sub_self] at hxy
    have : ((k : ZMod (nV5 q))).val = 0 := by rw [← hxy]; simp
    rw [ZMod.val_cast_of_lt hkn] at this
    omega
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩
  rw [hxy, cyclicNorm_natCast q k hkn]
  exact hin

/-- Transport of a `link` by the translation `x ↦ u + x`. -/
lemma G5_adj_add (u : ZMod (nV5 q)) (a b : ℕ) (h : link q a b) :
    (G5 q).Adj (u + (a : ZMod (nV5 q))) (u + (b : ZMod (nV5 q))) := by
  obtain ⟨hne, ha, hb, hin⟩ := h
  rcases Nat.lt_or_ge a b with hlt | hge
  · refine (G5_adj_core q _ _ (b - a) (by omega) (by omega) ?_ ?_).symm
    · push_cast [Nat.cast_sub hlt.le]; ring
    · have : min (b - a) (nV5 q - (b - a)) = cdist q a b := by
        simp [cdist, adist]; omega
      rw [this]; exact hin
  · have hlt : b < a := by omega
    refine G5_adj_core q _ _ (a - b) (by omega) (by omega) ?_ ?_
    · push_cast [Nat.cast_sub hlt.le]; ring
    · have : min (a - b) (nV5 q - (a - b)) = cdist q a b := by
        simp [cdist, adist]; omega
      rw [this]; exact hin

/-- Transport of a `link` by the reflection `x ↦ u - x`. -/
lemma G5_adj_sub (u : ZMod (nV5 q)) (a b : ℕ) (h : link q a b) :
    (G5 q).Adj (u - (a : ZMod (nV5 q))) (u - (b : ZMod (nV5 q))) := by
  obtain ⟨hne, ha, hb, hin⟩ := h
  rcases Nat.lt_or_ge a b with hlt | hge
  · refine G5_adj_core q _ _ (b - a) (by omega) (by omega) ?_ ?_
    · push_cast [Nat.cast_sub hlt.le]; ring
    · have : min (b - a) (nV5 q - (b - a)) = cdist q a b := by
        simp [cdist, adist]; omega
      rw [this]; exact hin
  · have hlt : b < a := by omega
    refine (G5_adj_core q _ _ (a - b) (by omega) (by omega) ?_ ?_).symm
    · push_cast [Nat.cast_sub hlt.le]; ring
    · have : min (a - b) (nV5 q - (a - b)) = cdist q a b := by
        simp [cdist, adist]; omega
      rw [this]; exact hin

end Aux

/-! ## The closed-form witness table -/

/-- The eight-case split of the non-distances `1 ≤ d ≤ ⌊n/2⌋`. -/
lemma nonDistance_cases (q : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q) (d : ℕ)
    (hd1 : 1 ≤ d) (hdh : 2 * d ≤ 11 * q - 8) (hnd : ¬ inD5 q d) :
    (d % 2 = 1 ∧ d ≤ q - 1) ∨ (d % 2 = 0 ∧ 2 ≤ d ∧ d ≤ q - 2) ∨
    (d % 2 = 1 ∧ q + 1 ≤ d ∧ d ≤ 2 * q - 3) ∨
    (d % 2 = 0 ∧ q + 2 ≤ d ∧ d ≤ 2 * q - 4) ∨
    (d % 2 = 1 ∧ 2 * q - 1 ≤ d ∧ d ≤ 3 * q - 5) ∨
    (d = 3 * q - 2) ∨
    (d % 2 = 1 ∧ 3 * q - 3 ≤ d ∧ d ≤ 4 * q - 4) ∨
    (d % 2 = 0 ∧ 3 * q ≤ d ∧ d ≤ 4 * q - 4) := by
  simp only [inD5, Nat.even_iff] at hnd
  omega

/-- Introduction rule for `link`, phrased purely in linear arithmetic so that
each instance can be discharged by `omega`. -/
lemma link_intro (q a b : ℕ) (hne : a ≠ b) (ha : a < 11 * q - 7) (hb : b < 11 * q - 7)
    (hin : ∀ k : ℕ, k = min ((a - b) + (b - a)) (11 * q - 7 - ((a - b) + (b - a))) →
      k = q ∨ (k % 2 = 0 ∧ 2 * q - 2 ≤ k ∧ k ≤ 3 * q - 4) ∨
        (4 * q - 3 ≤ k ∧ 2 * k ≤ 11 * q - 8)) :
    link q a b := by
  refine ⟨hne, ha, hb, ?_⟩
  rcases hin (cdist q a b) rfl with hk | hk | hk
  · exact Or.inl hk
  · exact Or.inr (Or.inl ⟨Nat.even_iff.2 hk.1, hk.2.1, hk.2.2⟩)
  · exact Or.inr (Or.inr hk)

/-- **The witness table.**  For every non-distance `d` there is a triangle
inside `N(0) ∩ N(d)`. -/
lemma exists_witness_triangle (q : ℕ) (hq : q % 2 = 0) (h6 : 6 ≤ q) (d : ℕ)
    (hd1 : 1 ≤ d) (hdh : 2 * d ≤ 11 * q - 8) (hnd : ¬ inD5 q d) :
    ∃ a1 a2 a3 : ℕ,
      link q a1 0 ∧ link q a2 0 ∧ link q a3 0 ∧
      link q a1 d ∧ link q a2 d ∧ link q a3 d ∧
      link q a1 a2 ∧ link q a1 a3 ∧ link q a2 a3 := by
  have hcases := nonDistance_cases q hq h6 d hd1 hdh hnd
  clear hnd
  rcases hcases with h | h | h | h | h | h | h | h
  · refine ⟨4 * q - 3 + d, 5 * q - 3 + d, 6 * q - 3 + d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨d + 2 * q - 2, d + 4 * q - 2, d + 6 * q - 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨4 * q - 3, 6 * q - 5, 8 * q - 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨4 * q - 2, 6 * q - 4, 10 * q - 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨d + 2 * q - 2, d + 4 * q - 2, d + 6 * q - 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨q, d + 2 * q, 10 * q - 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨d + q, d + 2 * q, 10 * q - 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)
  · refine ⟨q, d + 2 * q - 2, 10 * q - 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact link_intro _ _ _ (by omega) (by omega) (by omega) (fun k hk => by omega)

/-! ## Edge-maximality: adding any non-edge creates a K5

For a circulant it suffices to exhibit, for every non-distance class d, a
triangle {w1, w2, w3} inside N(0) ∩ N(d): then {0, d, w1, w2, w3} is a
5-clique once the edge {0, d} is added, and translation/negation symmetry of
the circulant transports the witness to an arbitrary non-adjacent pair
(u, v) = (u, u + δ) with cyclicNorm δ = d: use w_i ↦ u + w_i when
(v − u).val = d and w_i ↦ u − w_i when (u − v).val = d.

The complete closed-form witness table (machine-verified for every even q in
[6, 60]; each verification below is a finite conjunction of linear
inequalities and parity facts in (q, d), so `omega`-shaped after unfolding
`inD5`).  Non-distances 1 ≤ d ≤ ⌊n/2⌋ split as
[1, q−1] ∪ [q+1, 2q−3] ∪ {odd d : 2q−1 ≤ d ≤ 3q−5} ∪ [3q−3, 4q−4]
minus the distances ({q} ∪ evens [2q−2, 3q−4] ∪ [4q−3, ⌊n/2⌋]):

  class                          | witness triangle {w1, w2, w3}
  -------------------------------|--------------------------------
  d odd,  1 ≤ d ≤ q−1            | {4q−3+d, 5q−3+d, 6q−3+d}
  d even, 2 ≤ d ≤ q−2            | {d+2q−2, d+4q−2, d+6q−2}
  d odd,  q+1 ≤ d ≤ 2q−3         | {4q−3, 6q−5, 8q−3}   (constant in d)
  d even, q+2 ≤ d ≤ 2q−4         | {4q−2, 6q−4, 10q−7}  (constant in d)
  d odd,  2q−1 ≤ d ≤ 3q−5        | {d+2q−2, d+4q−2, d+6q−2}
  d = 3q−2 (even)                | {q, d+2q, 10q−7}
  d odd,  3q−3 ≤ d ≤ 4q−4        | {d+q, d+2q, 10q−7}
  d even, 3q ≤ d ≤ 4q−4          | {q, d+2q−2, 10q−7}

Worked verification examples (the others are identical in shape):

• d even, 2 ≤ d ≤ q−2, triangle {d+2q−2, d+4q−2, d+6q−2} ("shift triangle").
  Internal differences: 2q, 2q, 4q.  2q ∈ E since 2q−2 ≤ 2q ≤ 3q−4 (q ≥ 4);
  4q ∈ T since 4q−3 ≤ 4q and 2(4q) ≤ 11q−8 (q ≥ 8/3).
  Adjacency to 0: d+2q−2 is even in [2q−2, 3q−4] iff d ≤ q−2 ✓;
  d+4q−2 ∈ T: 2(d+4q−2) ≤ 11q−8 iff 2d ≤ 3q−4 ✓ (d ≤ q−2, q ≥ 4);
  d+6q−2 > ⌊n/2⌋, distance n−(d+6q−2) = 5q−5−d ∈ T iff 4q−3 ≤ 5q−5−d
  iff d ≤ q−2 ✓ and 2(5q−5−d) ≤ 11q−8 iff q ≥ 2d+2... for d ≤ q−2 this
  needs q−2 ≥ ... : 10q−10−2d ≤ 11q−8 iff −2 ≤ q+2d ✓ always.
  Adjacency to d: differences 2q−2 ∈ E, 4q−2 ∈ T, and n−(6q−2) = 5q−5 ∈ T
  (4q−3 ≤ 5q−5 for q ≥ 2; 2(5q−5) = 10q−10 ≤ 11q−8 for q ≥ 2). ∎

• d odd, q+1 ≤ d ≤ 2q−3, triangle {4q−3, 6q−5, 8q−3}.
  To 0: 4q−3 ∈ T; 6q−5: n−(6q−5) = 5q−2 ∈ T (2(5q−2) = 10q−4 ≤ 11q−8 iff
  q ≥ 4); 8q−3: n−(8q−3) = 3q−4 ∈ E (even ✓ since q even).
  To d: 4q−3−d ∈ [2q, 3q−4], even (d odd) → ∈ E; 6q−5−d ∈ [4q−2, 5q−6] ⊆ T
  (2(5q−6) ≤ 11q−8 iff q ≥ 4); 8q−3−d ∈ [6q, 7q−4]: that exceeds ⌊n/2⌋,
  n−(8q−3−d) = 3q−4+d ∈ [4q−3, 5q−7] ⊆ T ✓.
  Internal: 2q−2 ∈ E, 2q+2 ∈ E (needs q ≥ 6), 4q ∈ T. ∎ -/

variable (q : ℕ) [NeZero (nV5 q)]

/-- **Edge-maximality of the family graph.**  For every non-adjacent pair
u ≠ v there are three common neighbours forming a triangle (so adding the
edge {u,v} creates a K5).  Proof: the table above per distance class, then
transport by the translation x ↦ x + u and, if needed, the negation
x ↦ −x automorphisms of the circulant. -/
theorem G5_saturated (hq : Even q) (h6 : 6 ≤ q) (u v : ZMod (nV5 q))
    (huv : u ≠ v) (hnadj : ¬(G5 q).Adj u v) :
    ∃ w1 w2 w3 : ZMod (nV5 q),
      (G5 q).Adj w1 w2 ∧ (G5 q).Adj w1 w3 ∧ (G5 q).Adj w2 w3 ∧
      (G5 q).Adj u w1 ∧ (G5 q).Adj u w2 ∧ (G5 q).Adj u w3 ∧
      (G5 q).Adj v w1 ∧ (G5 q).Adj v w2 ∧ (G5 q).Adj v w3 := by
  have hq2 : q % 2 = 0 := Nat.even_iff.1 hq
  have hnval : nV5 q = 11 * q - 7 := rfl
  set m : ℕ := (v - u).val with hm
  have hmn : m < nV5 q := ZMod.val_lt _
  have hsub : ((m : ℕ) : ZMod (nV5 q)) = v - u := by
    rw [hm]; simp [ZMod.natCast_val, ZMod.cast_id]
  have hm0 : m ≠ 0 := by
    intro h
    apply huv
    have : v - u = 0 := by rw [← hsub, h]; simp
    have := sub_eq_zero.1 this
    exact this.symm
  set d : ℕ := min m (nV5 q - m) with hd
  have hcn1 : cyclicNorm (nV5 q) (v - u) = d := rfl
  have hnd : ¬ inD5 q d := by
    intro hin
    exact hnadj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨huv, Or.inr (by rw [hcn1]; exact hin)⟩)
  have hd1 : 1 ≤ d := by omega
  have hdh : 2 * d ≤ 11 * q - 8 := by omega
  obtain ⟨a1, a2, a3, l10, l20, l30, l1d, l2d, l3d, l12, l13, l23⟩ :=
    exists_witness_triangle q hq2 h6 d hd1 hdh hnd
  by_cases hle : m ≤ nV5 q - m
  · -- `v = u + d`
    have hdm : d = m := by omega
    have hv : v = u + ((d : ℕ) : ZMod (nV5 q)) := by
      rw [hdm, hsub]; ring
    refine ⟨u + ((a1 : ℕ) : ZMod (nV5 q)), u + ((a2 : ℕ) : ZMod (nV5 q)), u + ((a3 : ℕ) : ZMod (nV5 q)),
      G5_adj_add q u a1 a2 l12, G5_adj_add q u a1 a3 l13, G5_adj_add q u a2 a3 l23,
      by simpa using (G5_adj_add q u a1 0 l10).symm,
      by simpa using (G5_adj_add q u a2 0 l20).symm,
      by simpa using (G5_adj_add q u a3 0 l30).symm,
      by rw [hv]; exact (G5_adj_add q u a1 d l1d).symm,
      by rw [hv]; exact (G5_adj_add q u a2 d l2d).symm,
      by rw [hv]; exact (G5_adj_add q u a3 d l3d).symm⟩
  · -- `v = u - d`
    have hdm : d = nV5 q - m := by omega
    have hv : v = u - ((d : ℕ) : ZMod (nV5 q)) := by
      have hnm : ((nV5 q - m : ℕ) : ZMod (nV5 q)) = -((m : ℕ) : ZMod (nV5 q)) := by
        have hz : ((nV5 q - m : ℕ) : ZMod (nV5 q)) + ((m : ℕ) : ZMod (nV5 q)) = 0 := by
          rw [← Nat.cast_add]
          have hnm' : nV5 q - m + m = nV5 q := by omega
          rw [hnm', ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left hz
      rw [hdm, hnm, hsub]; ring
    refine ⟨u - ((a1 : ℕ) : ZMod (nV5 q)), u - ((a2 : ℕ) : ZMod (nV5 q)), u - ((a3 : ℕ) : ZMod (nV5 q)),
      G5_adj_sub q u a1 a2 l12, G5_adj_sub q u a1 a3 l13, G5_adj_sub q u a2 a3 l23,
      by simpa using (G5_adj_sub q u a1 0 l10).symm,
      by simpa using (G5_adj_sub q u a2 0 l20).symm,
      by simpa using (G5_adj_sub q u a3 0 l30).symm,
      by rw [hv]; exact (G5_adj_sub q u a1 d l1d).symm,
      by rw [hv]; exact (G5_adj_sub q u a2 d l2d).symm,
      by rw [hv]; exact (G5_adj_sub q u a3 d l3d).symm⟩


end DoublySaturated
