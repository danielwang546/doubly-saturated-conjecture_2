import Mathlib

/-! # The uniform "line model" and Line Lemma

This file develops an abstract, `q`-independent combinatorial model (the "line model")
used to bound the independence number of the Conjecture-2 circulant graph `G2`.

Setup.  A *column* is a subset of `ZMod 5` that is independent in the 5-cycle `C₅`
(no two of its elements differ by `±1`).  A *line assignment* is a function
`C : ℕ → Finset (ZMod 5)` assigning a column to each integer label.  Two points, one in
column `x` with value `i` and one in a later column `y` with value `j`, conflict when
`j - i` equals the *generic forbidden offset*
  `fgen d = 3`  if `d ∈ {1,2,4}`,   `fgen d = 2`  otherwise  (`d = y - x ≥ 1`).

The **Line Lemma** states that any window of `w ≥ 9` consecutive labels carries at most
`w + 1` points.  (This bound is tight and uniform in the ambient modulus `q`; it is the
combinatorial heart of the independence-number bound.)
-/

namespace LineModel

/-- A column `s : Finset (ZMod 5)` is independent in the 5-cycle: no two distinct elements
differ by `±1`. -/
def C5indep (s : Finset (ZMod 5)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i - j ≠ 1 ∧ i - j ≠ -1

instance : DecidablePred C5indep := fun s => by unfold C5indep; infer_instance

/-- The generic forbidden offset for label-distance `d ≥ 1`. -/
def fgen (d : ℕ) : ZMod 5 := if d = 1 ∨ d = 2 ∨ d = 4 then 3 else 2

/-- A line assignment `C` is valid on the window `[0, w)` if every column is `C₅`-independent
and no two points at labels `x < y < w` realize the generic forbidden offset. -/
def LineValid (w : ℕ) (C : ℕ → Finset (ZMod 5)) : Prop :=
  (∀ x, C5indep (C x)) ∧
    (∀ x y, x < y → y < w → ∀ i ∈ C x, ∀ j ∈ C y, (j - i : ZMod 5) ≠ fgen (y - x))

/-! ### Finite-automaton certificate for the Line Lemma

We scan the columns left to right, tracking the last four columns and a monotone set `F`
of "globally forbidden" values (those `v+2` for `v` occurring `≥ 5` columns back).  Columns
are encoded as 5-bit masks; the state is the 4 last masks plus the `F` mask.  A finite
value-iteration certificate (`Vfix`), verified by `native_decide`, shows the potential
`points - length` never exceeds `1` once the length is `≥ 9`. -/

/-- The `11` `C₅`-independent columns, as 5-bit masks. -/
def indepMasks : List ℕ :=
  (List.range 32).filter (fun m => let bit := fun i => m >>> i &&& 1 = 1
    ! ((bit 0 && bit 1) || (bit 1 && bit 2) || (bit 2 && bit 3) || (bit 3 && bit 4) || (bit 4 && bit 0)))

/-- Popcount (number of set bits among the low 5) as an integer. -/
def popc (m : ℕ) : ℤ := (List.range 5).foldl (fun a i => a + ((m >>> i &&& 1 : ℕ) : ℤ)) 0

/-- Natural forbidden offset at distance `d`: `3` for `d ∈ {1,2,4}`, else `2`. -/
def forb (d : ℕ) : ℕ := if d = 1 ∨ d = 2 ∨ d = 4 then 3 else 2

/-- Local constraint between an older column `co` and a new column `cn` at distance `d`. -/
def okD (co cn d : ℕ) : Bool := (List.range 5).all (fun v => if co >>> v &&& 1 = 1 then
  (List.range 5).all (fun v' => if cn >>> v' &&& 1 = 1 then (v' + 5 - v) % 5 ≠ forb d else true) else true)

/-- Values forbidden `5+` columns later by a column: `{v+2 : v ∈ col}`, as a mask. -/
def toF (c : ℕ) : ℕ := (List.range 5).foldl (fun a v => if c >>> v &&& 1 = 1 then a ||| (1 <<< ((v + 2) % 5)) else a) 0

/-- Automaton state: the four most recent column masks and the forbidden-set mask `F`. -/
abbrev St := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The successor state after appending column `col`. -/
def succSt (s : St) (col : ℕ) : St := (col, s.1, s.2.1, s.2.2.1, s.2.2.2.2 ||| toF s.2.2.2.1)

/-- A column `col` may be appended to state `s`. -/
def valid (s : St) (col : ℕ) : Bool :=
  okD s.1 col 1 && okD s.2.1 col 2 && okD s.2.2.1 col 3 && okD s.2.2.2.1 col 4 && (s.2.2.2.2 &&& col = 0)

/-- One relaxation step of value iteration over augmented states `(state, capped-length)`. -/
def relax (V : Std.HashMap (St × ℕ) ℤ) : Std.HashMap (St × ℕ) ℤ := Id.run do
  let mut out := V
  for (k, p) in V.toList do
    for col in indepMasks do
      if valid k.1 col then
        let nk := (succSt k.1 col, min (k.2 + 1) 9)
        let np := p + popc col - 1
        if np > out.getD nk (-1000) then out := out.insert nk np
  return out

/-- Iterate `relax` to a fixpoint (bounded fuel). -/
partial def fixV (V : Std.HashMap (St × ℕ) ℤ) (fuel : ℕ) : Std.HashMap (St × ℕ) ℤ :=
  match fuel with
  | 0 => V
  | n + 1 => let V2 := relax V
             if V2.size == V.size && (V2.toList.all (fun (k, p) => V.getD k (-1000) == p)) then V
             else fixV V2 n

/-- The value-iteration fixpoint: for each reachable augmented state, the maximum of
`points - length` over runs ending there. -/
def Vfix : Std.HashMap (St × ℕ) ℤ :=
  fixV (({} : Std.HashMap (St × ℕ) ℤ).insert (((0, 0, 0, 0, 0) : St), 0) 0) 200

/-- Certificate: the initial state has potential `0`. -/
theorem cert_init : Vfix.getD (((0, 0, 0, 0, 0) : St), 0) (-1000) = 0 := by native_decide

/-- Certificate: every reachable state at capped-length `9` has potential `≤ 1`. -/
theorem cert_bound : Vfix.toList.all (fun (k, p) => if k.2 == 9 then decide (p ≤ 1) else true) := by
  native_decide

/-- Certificate: `Vfix` is a Bellman super-solution and forward-closed. -/
theorem cert_super : Vfix.toList.all (fun (k, p) =>
    indepMasks.all (fun col => if valid k.1 col
      then let nk := (succSt k.1 col, min (k.2 + 1) 9)
           Vfix.contains nk && decide (Vfix.getD nk (-1000) ≥ p + popc col - 1) else true)) := by
  native_decide

/-- Certificate: the initial augmented state is present. -/
theorem cert_init_contains : Vfix.contains (((0, 0, 0, 0, 0) : St), 0) = true := by native_decide

/-! ### Bridge from `Finset (ZMod 5)` columns to the mask automaton -/

/-- Encode a column as a 5-bit mask. -/
def fmask (s : Finset (ZMod 5)) : ℕ := s.sum (fun v => 2 ^ v.val)

theorem fmask_empty : fmask ∅ = 0 := by decide

theorem popc_fmask : ∀ s : Finset (ZMod 5), popc (fmask s) = (s.card : ℤ) := by native_decide

theorem indepMasks_mem : ∀ s : Finset (ZMod 5), C5indep s ↔ fmask s ∈ indepMasks := by native_decide

theorem okD_char1 : ∀ A B : Finset (ZMod 5),
    okD (fmask A) (fmask B) 1 = decide (∀ i ∈ A, ∀ j ∈ B, (j - i : ZMod 5) ≠ fgen 1) := by native_decide

theorem okD_char2 : ∀ A B : Finset (ZMod 5),
    okD (fmask A) (fmask B) 2 = decide (∀ i ∈ A, ∀ j ∈ B, (j - i : ZMod 5) ≠ fgen 2) := by native_decide

theorem okD_char3 : ∀ A B : Finset (ZMod 5),
    okD (fmask A) (fmask B) 3 = decide (∀ i ∈ A, ∀ j ∈ B, (j - i : ZMod 5) ≠ fgen 3) := by native_decide

theorem okD_char4 : ∀ A B : Finset (ZMod 5),
    okD (fmask A) (fmask B) 4 = decide (∀ i ∈ A, ∀ j ∈ B, (j - i : ZMod 5) ≠ fgen 4) := by native_decide

theorem toF_fmask : ∀ A : Finset (ZMod 5), toF (fmask A) = fmask (A.image (fun v => v + 2)) := by
  native_decide

theorem or_fmask : ∀ A B : Finset (ZMod 5), fmask A ||| fmask B = fmask (A ∪ B) := by native_decide

theorem and_zero_disjoint : ∀ A B : Finset (ZMod 5), (fmask A &&& fmask B = 0) ↔ Disjoint A B := by
  native_decide

/-- From `contains`, the key/value pair is in `toList`. -/
theorem mem_toList_of_contains {k : St × ℕ} (h : Vfix.contains k = true) :
    (k, Vfix.getD k (-1000)) ∈ Vfix.toList := by
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  rw [Std.HashMap.contains_eq_isSome_getElem?] at h
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hh : Vfix[k]? with
  | none => rw [hh] at h; simp at h
  | some v => simp

end LineModel
