import RequestProject.Defs

/-! # Conjecture 2 of Przybocki–Mackey–Heule–Subercaseaux (arXiv:2604.21187)

For every odd t ≥ 17, the circulant graph on 5t-10 vertices with distances
[t-4, t-3] ∪ [t+1, (3t-9)/2] ∪ {(3t-5)/2} ∪ {2t-4} is doubly saturated R(3,t)-good.

A complete informal proof (with all case analyses and explicit witnesses) is in the
accompanying document `conjecture2_proof.md`; each lemma below carries a PROVIDED SOLUTION
comment summarizing the corresponding proof section. Throughout, q = t - 2 (odd, ≥ 15),
n = 5q.

Proof architecture:
  Lemma 0 (iso):    x ↦ 2x is an isomorphism G(q) ≅ G2(q).
  Lemma 1 (P1):     G2 is triangle-free — interval arithmetic on ±D₂.
  Lemma 2 (P2):     α(G2) ≤ q+1 — pentagon decomposition + line lemma + averaging.
  Lemma 3 (P3):     every non-edge of G2 has a common neighbour — explicit witness table.
  Lemma 4 (P4):     removing any edge of G2 leaves an independent (q+2)-set — explicit
                    templates in chain coordinates.
  Main theorem:     assemble and transfer through the isomorphism.
-/

namespace Conjecture2

/-! ## Foundational helper lemmas -/

section Basic

/-- The cyclic norm is invariant under negation. -/
theorem cyclicNorm_neg (n : ℕ) [NeZero n] (x : ZMod n) :
    cyclicNorm n (-x) = cyclicNorm n x := by
  unfold cyclicNorm
  rcases eq_or_ne x 0 with h | h
  · subst h; simp
  · rw [ZMod.neg_val' x]
    have hv : ZMod.val x < n := ZMod.val_lt x
    have hpos : 0 < ZMod.val x := by
      rcases Nat.eq_zero_or_pos (ZMod.val x) with h0 | h0
      · exact absurd (by rwa [ZMod.val_eq_zero] at h0) h
      · exact h0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The value of `2` in `ZMod (5q)` is `2` when `q ≥ 1`. -/
theorem val_two (q : ℕ) [NeZero (nV q)] (hq : 1 ≤ q) :
    ZMod.val (2 : ZMod (nV q)) = 2 := by
  have h : ((2 : ℕ) : ZMod (nV q)) = (2 : ZMod (nV q)) := by push_cast; ring
  rw [← h, ZMod.val_natCast_of_lt]
  simp only [nV]; omega

/-- Cyclic norm of a natural number cast, when the number is `< 5q`. -/
theorem cyclicNorm_natCast (q : ℕ) [NeZero (nV q)] (m : ℕ) (h : m < nV q) :
    cyclicNorm (nV q) (m : ZMod (nV q)) = min m (nV q - m) := by
  unfold cyclicNorm
  rw [ZMod.val_natCast_of_lt h]

end Basic

variable (q : ℕ) [NeZero (nV q)]

/-- Adjacency in `G2` is symmetric membership of the cyclic norm in `D₂`. -/
theorem G2_adj_iff (x y : ZMod (nV q)) :
    (G2 q).Adj x y ↔ x ≠ y ∧ inD2 q (cyclicNorm (nV q) (x - y)) := by
  unfold G2
  rw [SimpleGraph.fromRel_adj]
  have : cyclicNorm (nV q) (y - x) = cyclicNorm (nV q) (x - y) := by
    rw [show y - x = -(x - y) by ring, cyclicNorm_neg]
  rw [this]
  tauto

/-- Complement of a graph isomorphism. -/
def Iso.compl {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W} (e : H ≃g K) :
    Hᶜ ≃g Kᶜ := by
  refine ⟨e.toEquiv, ?_⟩
  intro a b
  simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, e.map_adj_iff]

/-- Adjacency in `G` is symmetric membership of the cyclic norm in `D`. -/
theorem G_adj_iff (x y : ZMod (nV q)) :
    (G q).Adj x y ↔ x ≠ y ∧ inD q (cyclicNorm (nV q) (x - y)) := by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  have : cyclicNorm (nV q) (y - x) = cyclicNorm (nV q) (x - y) := by
    rw [show y - x = -(x - y) by ring, cyclicNorm_neg]
  rw [this]
  tauto

/-
PROVIDED SOLUTION (Lemma 0). Since gcd(2, 5q) = 1, doubling is a bijection of ℤ/5q.
It suffices to show ‖x‖ ∈ D ↔ ‖2x‖ ∈ D₂ for all x. Compute the doubled distances:
2(q-2) = 2q-4; 2(q-1) = 2q-2; 2·(3q+1)/2 = 3q+1 whose norm is 2q-1; 2·2q = 4q whose norm
is q; and 2·[q+3, (3q-3)/2] consists of the even numbers of [2q+6, 3q-3], of which those
≤ (5q-1)/2 remain and those ≥ (5q+1)/2 reflect to the odd numbers of [2q+3, (5q-1)/2];
the union is {2q+3} ∪ [2q+5, (5q-1)/2]. Both sets have (q+1)/2 elements, so the map of
distance classes is onto D₂.
-/
/- `2` is coprime to `5q` when `q` is odd. -/
omit [NeZero (nV q)] in
theorem coprime_two (hq : Odd q) : Nat.Coprime 2 (nV q) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rcases hq with ⟨k, hk⟩
  simp only [nV]; omega

/- Pure natural-number core of the norm bijection: doubling maps `D` onto `D₂`. -/
set_option maxHeartbeats 8000000 in
omit [NeZero (nV q)] in
theorem norm_bij_nat (hq : Odd q) (hq15 : 15 ≤ q) (a : ℕ) (ha : a < 5 * q) :
    inD q (min a (5 * q - a)) ↔
      inD2 q (min ((2 * a) % (5 * q)) (5 * q - (2 * a) % (5 * q))) := by
  unfold inD inD2
  obtain ⟨k, hk⟩ := hq
  rcases lt_or_ge (2 * a) (5 * q) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- The norm bijection in `ZMod (5q)`: `‖x‖ ∈ D ↔ ‖2x‖ ∈ D₂`. -/
theorem norm_bij (hq : Odd q) (hq15 : 15 ≤ q) (x : ZMod (nV q)) :
    inD q (cyclicNorm (nV q) x) ↔ inD2 q (cyclicNorm (nV q) (2 * x)) := by
  have hv2 : ((2 : ZMod (nV q)) * x).val = (2 * x.val) % (5 * q) := by
    rw [ZMod.val_mul, val_two q (by omega)]
  have hlt : x.val < 5 * q := by have := ZMod.val_lt x; simpa [nV] using this
  have hcore := norm_bij_nat q hq hq15 x.val hlt
  simpa [cyclicNorm, nV, hv2] using hcore

theorem iso_G_G2 (hq : Odd q) (hq15 : 15 ≤ q) : Nonempty (G q ≃g G2 q) := by
  have hcop := coprime_two q hq
  let u : (ZMod (nV q))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (↑u : ZMod (nV q)) = 2 := by
    show (↑(ZMod.unitOfCoprime 2 hcop) : ZMod (nV q)) = 2
    rw [ZMod.coe_unitOfCoprime]; norm_num
  let e : ZMod (nV q) ≃ ZMod (nV q) :=
    ⟨fun x => 2 * x, fun x => (↑u⁻¹ : ZMod (nV q)) * x,
      by intro x; show (↑u⁻¹ : ZMod (nV q)) * (2 * x) = x;
         rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul],
      by intro x; show 2 * ((↑u⁻¹ : ZMod (nV q)) * x) = x;
         rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  show (G2 q).Adj (2 * a) (2 * b) ↔ (G q).Adj a b
  rw [G2_adj_iff, G_adj_iff]
  have hfact : (2 : ZMod (nV q)) * a - 2 * b = 2 * (a - b) := by ring
  constructor
  · rintro ⟨hne, hin⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    rw [hfact] at hin
    exact (norm_bij q hq hq15 (a - b)).mpr hin
  · rintro ⟨hne, hin⟩
    refine ⟨fun h => hne (e.injective h), ?_⟩
    rw [hfact]
    exact (norm_bij q hq hq15 (a - b)).mp hin


end Conjecture2
