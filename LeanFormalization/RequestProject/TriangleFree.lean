import RequestProject.Core

namespace Conjecture2

variable (q : ℕ) [NeZero (nV q)]

/-
PROVIDED SOLUTION (Lemma 1, triangle-freeness). Let A ⊂ ℤ/5q be the set of nonzero
residues with norm in D₂; A = {q, 4q} ∪ M ∪ M' with
M = {2q-4, 2q-2, 2q-1, 2q+3} ∪ [2q+5, (5q-1)/2] and M' = 5q - M. A triangle yields
α, β ∈ A with α + β ∈ A. Case analysis (q ≥ 15):
(1) q+q = 2q ∉ A. (2) q+4q = 0 ∉ A. (3) 4q+4q = 3q ∉ A.
(4) q + β, β ∈ M∪M': sum ∈ [3q-4, 4q+4], and A∩[3q-4,4q+4] = {3q-3,3q+1,3q+2,3q+4,4q},
    forcing β ∈ {2q-3, 2q+1, 2q+2, 2q+4, 3q}, none of which is in M∪M'.
(5) 4q + β: sum ≡ β - q ∈ [q-4, 2q+4], A∩ = {q, 2q-4, 2q-2, 2q-1, 2q+3}, forcing
    β ∈ {2q, 3q-4, 3q-2, 3q-1, 3q+3}, none in M∪M'.
(6) α, β ∈ M: sum ∈ [4q-8, 5q-1] and A∩ = {4q}. With S = {2q-4,2q-2,2q-1,2q+3},
    I = [2q+5,(5q-1)/2]: S+S misses 4q (finite check of ten sums); S+I = 4q would need
    I ∋ 2q+4, 2q+2, 2q+1 or 2q-3, all excluded; I+I ≥ 4q+10.
(7) α, β ∈ M': negate and apply (6), as A = -A.
(8) α ∈ M, β ∈ M': sum = α - m with m ∈ M, |α - m| ≤ (q+7)/2 < q, and A has no
    element of norm < q.
-/
/- Pure natural-number core of triangle-freeness: `(A + A) ∩ A = ∅`, where `A` is the set of
nonzero residues whose cyclic norm lies in `D₂`. Here `a`, `b` are the residue values and
`(a+b) % (5q)` the value of the sum. -/
set_option maxHeartbeats 4000000 in
omit [NeZero (nV q)] in
theorem no_triangle_nat (hq15 : 15 ≤ q) (a b : ℕ)
    (ha : a < 5 * q) (hb : b < 5 * q)
    (hA : inD2 q (min a (5 * q - a))) (hB : inD2 q (min b (5 * q - b))) :
    ¬ inD2 q (min ((a + b) % (5 * q)) (5 * q - (a + b) % (5 * q))) := by
  unfold inD2 at *
  have hmod : (a + b) % (5 * q) = a + b ∨ (a + b) % (5 * q) = a + b - 5 * q := by
    rcases lt_or_ge (a + b) (5 * q) with h | h
    · left; rw [Nat.mod_eq_of_lt h]
    · right; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  rcases hmod with hm | hm <;> rw [hm] <;> omega

/-- `(A + A) ∩ A = ∅` in `ZMod (5q)`: if two residues have norm in `D₂`, their sum does not. -/
theorem no_triangle_sum (hq15 : 15 ≤ q) (α β : ZMod (nV q))
    (hα : inD2 q (cyclicNorm (nV q) α)) (hβ : inD2 q (cyclicNorm (nV q) β)) :
    ¬ inD2 q (cyclicNorm (nV q) (α + β)) := by
  have hval : ((α + β : ZMod (nV q))).val = (α.val + β.val) % (5 * q) := by
    rw [ZMod.val_add]
  have key := no_triangle_nat q hq15 α.val β.val
    (by have := ZMod.val_lt α; simpa [nV] using this)
    (by have := ZMod.val_lt β; simpa [nV] using this)
    (by simpa [cyclicNorm, nV] using hα)
    (by simpa [cyclicNorm, nV] using hβ)
  intro hc
  exact key (by simpa [cyclicNorm, nV, hval] using hc)

theorem G2_triangleFree (_hq : Odd q) (hq15 : 15 ≤ q) : (G2 q).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  rw [G2_adj_iff] at hab hac hbc
  -- α = b - a, β = c - b, α + β = c - a
  have hα : inD2 q (cyclicNorm (nV q) (b - a)) := by
    rw [show b - a = -(a - b) by ring, cyclicNorm_neg]; exact hab.2
  have hβ : inD2 q (cyclicNorm (nV q) (c - b)) := by
    rw [show c - b = -(b - c) by ring, cyclicNorm_neg]; exact hbc.2
  have hsum : inD2 q (cyclicNorm (nV q) ((b - a) + (c - b))) := by
    rw [show (b - a) + (c - b) = -(a - c) by ring, cyclicNorm_neg]; exact hac.2
  exact no_triangle_sum q hq15 (b - a) (c - b) hα hβ hsum

end Conjecture2
