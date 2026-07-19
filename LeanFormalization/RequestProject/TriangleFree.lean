import RequestProject.Core

namespace DoublySaturated

variable (q : ℕ) [NeZero (nV q)]

/- Pure natural-number core of triangle-freeness: `(A + A) ∩ A = ∅`, where `A` is the set of
nonzero residues whose cyclic norm lies in `D₂`.  Here `a`, `b` are the residue values and
`(a+b) % (5q)` the value of the sum.

For odd `q` the interval bound `2*d ≤ 5*q` is equivalent to `2*d ≤ 5*q - 1`, so the odd branch
supplies `q % 2 = 1` to let `omega` close the goal at `q ≥ 15`; the even branch uses `q ≥ 18`. -/
set_option maxHeartbeats 4000000 in
omit [NeZero (nV q)] in
theorem no_triangle_nat (hgood : Good q) (a b : ℕ)
    (ha : a < 5 * q) (hb : b < 5 * q)
    (hA : inD2 q (min a (5 * q - a))) (hB : inD2 q (min b (5 * q - b))) :
    ¬ inD2 q (min ((a + b) % (5 * q)) (5 * q - (a + b) % (5 * q))) := by
  unfold inD2 at *
  have hmod : (a + b) % (5 * q) = a + b ∨ (a + b) % (5 * q) = a + b - 5 * q := by
    rcases lt_or_ge (a + b) (5 * q) with h | h
    · left; rw [Nat.mod_eq_of_lt h]
    · right; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  rcases hgood with ⟨hodd, hq15⟩ | ⟨heven, hq18⟩
  · have hpar : q % 2 = 1 := Nat.odd_iff.mp hodd
    rcases hmod with hm | hm <;> rw [hm] <;> omega
  · rcases hmod with hm | hm <;> rw [hm] <;> omega

/-- `(A + A) ∩ A = ∅` in `ZMod (5q)`: if two residues have norm in `D₂`, their sum does not. -/
theorem no_triangle_sum (hgood : Good q) (α β : ZMod (nV q))
    (hα : inD2 q (cyclicNorm (nV q) α)) (hβ : inD2 q (cyclicNorm (nV q) β)) :
    ¬ inD2 q (cyclicNorm (nV q) (α + β)) := by
  have hval : ((α + β : ZMod (nV q))).val = (α.val + β.val) % (5 * q) := by
    rw [ZMod.val_add]
  have key := no_triangle_nat q hgood α.val β.val
    (by have := ZMod.val_lt α; simpa [nV] using this)
    (by have := ZMod.val_lt β; simpa [nV] using this)
    (by simpa [cyclicNorm, nV] using hα)
    (by simpa [cyclicNorm, nV] using hβ)
  intro hc
  exact key (by simpa [cyclicNorm, nV, hval] using hc)

/-- **Triangle-freeness.**  `G2 q` has no triangle. -/
theorem G2_triangleFree (hgood : Good q) : (G2 q).CliqueFree 3 := by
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
  exact no_triangle_sum q hgood (b - a) (c - b) hα hβ hsum

end DoublySaturated
