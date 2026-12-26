module
public import Conjectures.Erdos.P931.IntegerMultiChecks

@[expose] public section

/-!
# Fast structural checks and exact Bernstein cover for `(k, l, d) = (5, 3, 2)`

Proves the exact characteristic-zero `homogeneousCoverCheck 5 3 4 2` for the frozen
`468 × 490` Bernstein matrix (without extra semantic assumptions) and provides a
factored `770 × 770` Bernstein-lifted sparse Markowitz LU proof (`P * M * Q = L * U`)
using balanced pairwise sparse row merging (`mergeFold`) plus direct kernel checking.

Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used;
no `sorry`, no `native_decide`, and no `maxRecDepth` / `maxHeartbeats` increase.
-/
namespace Conjectures.Erdos.P931.IntegerBernsteinChecks
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- Additive sparse list lookup (agrees with `evalSparseList` on strictly sorted lists,
and distributes unconditionally over `++`, `flatMap`, `scaleSparse`, `mergeTwo`, `mergeFold`). -/
def evalSparseSum (xs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  match xs with
  | [] => 0
  | (i, a) :: rest => (if i == k then a else 0) + evalSparseSum rest k

private theorem evalSparseSum_eq_evalSparseList_of_sorted (xs : List (ℕ × ℕ))
    (hs : isSortedLt xs = true) (k : ℕ) :
    evalSparseSum xs k = evalSparseList xs k := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have hxs_s : isSortedLt xs = true := by
      cases xs with | nil => rfl | cons r rs => exact ((Bool.and_eq_true _ _).mp hs).2
    simp only [evalSparseSum, evalSparseList]
    by_cases hk : a = k
    · subst hk
      have hzero : ∀ q ∈ xs, q.1 ≠ a := by
        have hlt : ∀ (ys : List (ℕ × ℕ)) (h v : ℕ), isSortedLt ((h, v) :: ys) = true → ∀ q ∈ ys, h < q.1 := by
          intro ys
          induction ys with
          | nil => intro _ _ _ _ hq; cases hq
          | cons r rs ihr =>
            intro h v hs q hq
            have hand := (Bool.and_eq_true _ _).mp hs
            have hhr : h < r.1 := of_decide_eq_true hand.1
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hhr
            · have hrs : isSortedLt ((r.1, r.2) :: rs) = true := hand.2
              have := ihr r.1 r.2 hrs q hq'
              exact Nat.lt_trans hhr this
        intro q hq
        exact Nat.ne_of_gt (hlt xs a b hs q hq)
      have hrest : evalSparseSum xs a = 0 := by
        clear ih hs hxs_s
        induction xs with
        | nil => rfl
        | cons r rs ihr =>
          rcases r with ⟨u, v⟩
          have hne : u ≠ a := hzero (u, v) (by simp)
          have hres := ihr (fun q hq => hzero q (by simp [hq]))
          simp [evalSparseSum, beq_false_of_ne hne, hres]
      simp [hrest]
    · simp [beq_false_of_ne hk, ih hxs_s]

private theorem evalSparseSum_eq_zero_of_all_ne (xs : List (ℕ × ℕ)) (k : ℕ)
    (h : ∀ p ∈ xs, p.1 ≠ k) : evalSparseSum xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp [evalSparseSum, beq_false_of_ne (h (a, b) (by simp)),
      ih (fun q hq => h q (by simp [hq]))]

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

private theorem nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true :=
  Nat.beq_eq.mpr h

/-! ### 1. Exact Bernstein basis and rational row cover -/

/-- Frozen Bernstein coefficient `4^(v/2) * C(4 - v/2, t - v/2)` for even `v ≤ 8`. -/
def bernNat (v t : ℕ) : ℕ :=
  let q := v / 2
  if q ≤ t ∧ t ≤ 4 then 4 ^ q * (4 - q).choose (t - q) else 0

def polyAddQ : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddQ xs ys

def polyMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, bs => polyAddQ (bs.map (a * ·)) (0 :: polyMulQ as bs)

def polyPowQ (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | e + 1 => polyMulQ p (polyPowQ p e)

/-- Exact rational coefficient of `τ^dd` in `U^t * (1 - U)^(4 - t)` with `U = (j_label + τ)^2 / 4`.
Indexed by Lean's label index `j ∈ {0, 1, 2}` (labels `{-2, 0, 2}`). -/
def bernCoeff (j dd t : ℕ) : ℚ :=
  let jl : ℚ := labelQ 3 j
  let u : List ℚ := [jl * jl / 4, jl / 2, 1 / 4]
  let oneMinusU : List ℚ := [1 - jl * jl / 4, -(jl / 2), -(1 / 4)]
  (polyMulQ (polyPowQ u t) (polyPowQ oneMinusU (4 - t))).getD dd 0

def checkBernIdentity : Bool :=
  (List.range 3).all fun j =>
  (List.range 13).all fun dd =>
  (List.range 5).all fun q =>
    let v := 2 * q
    let lhs : ℚ := (bin v dd (labelZ 3 j) : ℚ)
    let rhs : ℚ := ((List.range 5).map fun t => bernCoeff j dd t * (bernNat v t : ℚ)).sum
    decide (lhs = rhs)

theorem checkBernIdentity_true : checkBernIdentity = true := by decide +kernel

theorem bin_eq_bern_sum (j dd v : ℕ) (hj : j < 3) (hd : dd < 13)
    (hve : v % 2 = 0) (hvb : v ≤ 8) :
    (bin v dd (labelZ 3 j) : ℚ) =
      ∑ t : Fin 5, bernCoeff j dd t.val * (bernNat v t.val : ℚ) := by
  have h1 := List.all_eq_true.mp checkBernIdentity_true j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 dd (List.mem_range.mpr hd)
  have h3 := List.all_eq_true.mp h2 (v / 2) (List.mem_range.mpr (by omega))
  have hv : 2 * (v / 2) = v := by omega
  rw [hv] at h3
  have heq := of_decide_eq_true h3
  rw [heq]
  simp [List.range_succ, Fin.sum_univ_five, add_assoc]

/-- Specification of one row of the frozen `468 × 490` Bernstein matrix.
- `x = 0`: collapsed row picking out `m.s = h` with `z = 0`.
- `x ≠ 0`: ordinary Bernstein row with `z = needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩`. -/
structure BRowSpec where
  i : ℕ
  r : ℕ
  t : ℕ
  h : ℕ
  x : ℕ
  y : ℕ
  j0 : ℕ
  deriving DecidableEq, Repr

def bspecEntry (bs : BRowSpec) (m : Col 13) : ℤ :=
  if bs.x = 0 then
    if m.s = bs.h then bin m.u bs.r (labelZ 5 bs.i) * (bernNat m.v bs.t : ℤ) else 0
  else
    let q := needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩
    if bs.h ≤ m.s then
      bin m.u bs.r (labelZ 5 bs.i) * (bernNat m.v bs.t : ℤ) *
        (m.s.choose bs.h : ℤ) * q.num ^ (m.s - bs.h) * (q.den : ℤ) ^ (13 - m.s)
    else 0

theorem needCentre_53_reflect_i {i j x y r d t : ℕ} (hi : i < 5) (hj : j < 3) :
    needCentre 5 3 ⟨4 - i, j, x, y, r, d, t⟩ = needCentre 5 3 ⟨i, j, x, y, r, d, t⟩ := by
  have h := needCentre_reflect_i (k := 5) (l := 3) (x := x) (y := y) (r := r) (d := d) (t := t) hi hj
  norm_num at h
  exact h

theorem needCentre_53_reflect_j {i j x y r d t : ℕ} (hi : i < 5) (hj : j < 3) :
    needCentre 5 3 ⟨i, 2 - j, x, y, r, d, t⟩ = needCentre 5 3 ⟨i, j, x, y, r, d, t⟩ := by
  have h := needCentre_reflect_j (k := 5) (l := 3) (x := x) (y := y) (r := r) (d := d) (t := t) hi hj
  norm_num at h
  exact h

private theorem bin_neg_even {u r : ℕ} (z : ℤ) (hu : u % 2 = 0) :
    bin u r (-z) = (-1 : ℤ) ^ r * bin u r z := by
  unfold bin
  by_cases hr : r ≤ u
  · rw [neg_eq_neg_one_mul z, mul_pow]
    have hpow : (-1 : ℤ) ^ (u - r) = (-1 : ℤ) ^ r := by
      rcases Nat.even_or_odd r with hre | hro
      · have : Even (u - r) := Nat.even_iff.mpr (by have := Nat.even_iff.mp hre; omega)
        rw [this.neg_one_pow, hre.neg_one_pow]
      · have : Odd (u - r) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hro; omega)
        rw [this.neg_one_pow, hro.neg_one_pow]
    calc
      (u.choose r : ℤ) * ((-1 : ℤ) ^ (u - r) * z ^ (u - r))
        = (-1 : ℤ) ^ (u - r) * ((u.choose r : ℤ) * z ^ (u - r)) := by ring
      _ = (-1 : ℤ) ^ r * ((u.choose r : ℤ) * z ^ (u - r)) := by rw [hpow]
  · simp [Nat.choose_eq_zero_of_lt (by omega : u < r)]

theorem bin_zero_odd_zero {u r : ℕ} (hu : u % 2 = 0) (hr : r % 2 = 1) :
    bin u r 0 = 0 := by
  unfold bin
  by_cases h : r = u
  · omega
  · by_cases hle : r ≤ u
    · rw [zero_pow (by omega : u - r ≠ 0), mul_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega : u < r)]

/-- Collapsed expansion of an ordinary Bernstein row into `x = 0` rows. -/
theorem bspecEntry_eq_collapsed_sum (i r t h x y j0 : ℕ) (m : Col 13) :
    bspecEntry ⟨i, r, t, h, x, y, j0⟩ m =
      if x = 0 then bspecEntry ⟨i, r, t, h, 0, 0, 0⟩ m
      else
        let q := needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩
        ∑ h' : Fin 14,
          (if h ≤ h'.val then
            (h'.val.choose h : ℤ) * q.num ^ (h'.val - h) * (q.den : ℤ) ^ (13 - h'.val)
          else 0) * bspecEntry ⟨i, r, t, h'.val, 0, 0, 0⟩ m := by
  by_cases hx : x = 0
  · subst hx; simp [bspecEntry]
  · simp only [hx, ite_false, bspecEntry, ite_true]
    have hs : m.s < 14 := by have := m.bound; omega
    have hsum : (∑ h' : Fin 14,
        (if h ≤ h'.val then
          (h'.val.choose h : ℤ) * (needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).num ^ (h'.val - h) *
            ((needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).den : ℤ) ^ (13 - h'.val)
        else 0) *
        (if m.s = h'.val then bin m.u r (labelZ 5 i) * (bernNat m.v t : ℤ) else 0)) =
      (if h ≤ m.s then
        (m.s.choose h : ℤ) * (needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).num ^ (m.s - h) *
          ((needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).den : ℤ) ^ (13 - m.s)
      else 0) * (bin m.u r (labelZ 5 i) * (bernNat m.v t : ℤ)) := by
      have hterm : ∀ h' : Fin 14,
          (if h ≤ h'.val then
            (h'.val.choose h : ℤ) * (needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).num ^ (h'.val - h) *
              ((needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).den : ℤ) ^ (13 - h'.val)
          else 0) *
          (if m.s = h'.val then bin m.u r (labelZ 5 i) * (bernNat m.v t : ℤ) else 0) =
          if h' = ⟨m.s, hs⟩ then
            (if h ≤ m.s then
              (m.s.choose h : ℤ) * (needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).num ^ (m.s - h) *
                ((needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩).den : ℤ) ^ (13 - m.s)
            else 0) * (bin m.u r (labelZ 5 i) * (bernNat m.v t : ℤ))
          else 0 := by
        intro h'
        by_cases heq : h' = ⟨m.s, hs⟩
        · subst heq; simp
        · have hne : m.s ≠ h'.val := fun hval => heq (Fin.ext hval.symm)
          simp [heq, hne]
      simp_rw [hterm]
      simp
    rw [hsum]
    by_cases ht : h ≤ m.s
    · simp only [ht, ite_true]; ring
    · simp [ht]

/-- Every ordinary `intEntry 5 3 a m` with `a.x > 0` expands as an exact `ℚ`-linear
combination of `bspecEntry` rows (for even `u, v ≤ 8`). -/
theorem intEntry_53_eq_bern_sum (a : Need) (m : Col 13)
    (hi : a.i < 5) (hj : a.j < 3) (hd : a.d < 13) (hx : 0 < a.x)
    (hue : m.u % 2 = 0) (hve : m.v % 2 = 0) (hvb : m.v ≤ 8) :
    (intEntry 5 3 a m : ℚ) =
      let i_rep := if a.i < 2 then 4 - a.i else a.i
      let j_rep := if a.j = 0 then 2 else a.j
      let sgn : ℚ := if a.i < 2 then ((-1 : ℤ) ^ a.r : ℚ) else 1
      if i_rep = 2 ∧ a.r % 2 = 1 then 0
      else
        ∑ t : Fin 5,
          sgn * bernCoeff a.j a.d t.val *
            (bspecEntry ⟨i_rep, a.r, t.val, a.t, a.x, a.y, j_rep⟩ m : ℚ) := by
  dsimp only
  have hi_eqZ : bin m.u a.r (labelZ 5 a.i) =
      (if a.i < 2 then (-1 : ℤ) ^ a.r else 1) *
      bin m.u a.r (labelZ 5 (if a.i < 2 then 4 - a.i else a.i)) := by
    by_cases hlt : a.i < 2
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have href := labelZ_reflect (k := 5) hi
      have hneg : labelZ 5 a.i = -labelZ 5 (4 - a.i) := by linarith
      rw [hneg]
      exact bin_neg_even (labelZ 5 (4 - a.i)) hue
    · rw [ite_eq_right hlt, ite_eq_right hlt, one_mul]
  have hz_eq : needCentre 5 3 a =
      needCentre 5 3 ⟨if a.i < 2 then 4 - a.i else a.i, if a.j = 0 then 2 else a.j, a.x, a.y, a.r, 0, a.t⟩ := by
    have h1 : needCentre 5 3 a = needCentre 5 3 ⟨a.i, a.j, a.x, a.y, a.r, 0, a.t⟩ := rfl
    rw [h1]
    have h2 : needCentre 5 3 ⟨a.i, a.j, a.x, a.y, a.r, 0, a.t⟩ =
        needCentre 5 3 ⟨if a.i < 2 then 4 - a.i else a.i, a.j, a.x, a.y, a.r, 0, a.t⟩ := by
      by_cases hlt : a.i < 2
      · rw [ite_eq_left hlt]; exact (needCentre_53_reflect_i hi hj).symm
      · rw [ite_eq_right hlt]
    rw [h2]
    by_cases hj0 : a.j = 0
    · rw [ite_eq_left hj0]
      have hri : (if a.i < 2 then 4 - a.i else a.i) < 5 := by split_ifs <;> omega
      have h := needCentre_53_reflect_j (x := a.x) (y := a.y) (r := a.r) (d := 0) (t := a.t) hri hj
      simpa [hj0] using h.symm
    · rw [ite_eq_right hj0]
  by_cases hzero : (if a.i < 2 then 4 - a.i else a.i) = 2 ∧ a.r % 2 = 1
  · rw [ite_eq_left hzero]
    unfold intEntry
    by_cases ht : a.t ≤ m.s
    · rw [ite_eq_left ht]
      have hbz : bin m.u a.r (labelZ 5 2) = 0 := by
        have h0 : labelZ 5 2 = (0 : ℤ) := by decide
        rw [h0]
        unfold bin
        by_cases h : a.r = m.u
        · omega
        · by_cases hle : a.r ≤ m.u
          · rw [zero_pow (by omega : m.u - a.r ≠ 0), mul_zero]
          · simp [Nat.choose_eq_zero_of_lt (by omega : m.u < a.r)]
      have hbi : bin m.u a.r (labelZ 5 a.i) = 0 := by rw [hi_eqZ, hzero.1, hbz, mul_zero]
      rw [hbi, zero_mul, zero_mul, zero_mul, zero_mul, Int.cast_zero]
    · simp [ht]
  · rw [ite_eq_right hzero]
    unfold intEntry bspecEntry
    have hax : a.x ≠ 0 := Nat.ne_of_gt hx
    simp only [hax, ite_false]
    by_cases ht : a.t ≤ m.s
    · rw [ite_eq_left ht]
      simp_rw [ite_eq_left ht]
      have hsum_v : ((bin m.v a.d (labelZ 3 a.j) : ℤ) : ℚ) =
          ∑ t : Fin 5, bernCoeff a.j a.d t.val * (bernNat m.v t.val : ℚ) := by
        have hv0 := bin_eq_bern_sum a.j a.d m.v hj hd hve hvb
        have hbin_cast : ((bin m.v a.d (labelZ 3 a.j) : ℤ) : ℚ) = bin m.v a.d (labelZ 3 a.j : ℚ) := by
          unfold bin; simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        exact hbin_cast.trans (by
          have hq := hv0
          unfold bin at hq ⊢
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hq)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [hi_eqZ, Int.cast_mul, hsum_v, hz_eq]
      by_cases hlt : a.i < 2
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        simp_rw [ite_eq_left hlt]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t _; push_cast; ring
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        simp_rw [ite_eq_right hlt]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t _; push_cast; ring
    · simp [ht]

/-- Decidable check that the Bernstein matrix covers every `(i_rep, r, t, h, x, y, j_rep)`
needed by `needs 5 3 13 4 2`. -/
def checkBSpecCover (specs : List BRowSpec) : Bool :=
  (needs 5 3 13 4 2).all fun a =>
    let i_rep := if a.i < 2 then 4 - a.i else a.i
    let j_rep := if a.j = 0 then 2 else a.j
    if i_rep = 2 ∧ a.r % 2 = 1 then true
    else
      (List.range 5).all fun t =>
        if bernCoeff a.j a.d t == 0 then true
        else
          let collapsed := (List.range 14).all fun h' =>
            specs.contains ⟨i_rep, a.r, t, h', 0, 0, 0⟩
          collapsed || specs.contains ⟨i_rep, a.r, t, a.t, a.x, a.y, j_rep⟩

private theorem combine_flatMap {α : Type*} {R : ℕ} (xs : List α) (f : α → List (Fin R × ℚ))
    (v : Fin R → ℚ) :
    combine (xs.flatMap f) v = (xs.map fun x => combine (f x) v).sum := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, combine, List.map_append,
      List.sum_append]
    exact congrArg _ ih

/-- `homogeneousCoverCheck 5 3 4 2 cols U comb = true` directly from `checkBSpecCover`
(no rational GCDs or 184-digit integers inside `decide +kernel`). -/
theorem homogeneousCoverCheck_of_bspec {N R : ℕ}
    (cols : Fin N → Col 13)
    (hpar : ∀ j : Fin N, (cols j).u % 2 = 0 ∧ (cols j).v % 2 = 0 ∧ (cols j).v ≤ 8)
    (U : Matrix (Fin R) (Fin N) ℤ)
    (specs : List BRowSpec)
    (hU : ∀ (r : Fin R) (j : Fin N),
      U r j = bspecEntry (specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩) (cols j))
    (hlen : specs.length = R)
    (hcov : checkBSpecCover specs = true) :
    ∃ comb : Need → List (Fin R × ℚ),
      homogeneousCoverCheck 5 3 4 2 cols U comb = true := by
  classical
  have hmem_idx : ∀ s : BRowSpec, s ∈ specs →
      ∃ idx : Fin R, specs.getD idx.val ⟨0, 0, 0, 0, 0, 0, 0⟩ = s := by
    intro s hs
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hs
    refine ⟨⟨idx, by omega⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hidx, heq]
  have hrow_exists : ∀ (bs : BRowSpec), bs.x ≠ 0 →
      ((specs.contains bs = true) ∨
        ((List.range 14).all fun h' => specs.contains ⟨bs.i, bs.r, bs.t, h', 0, 0, 0⟩) = true) →
      ∃ l : List (Fin R × ℚ),
        ∀ j : Fin N, (bspecEntry bs (cols j) : ℚ) = combine l (fun i => (U i j : ℚ)) := by
    intro bs hx h
    rcases h with hmem | hcol
    · have hm : bs ∈ specs := List.contains_iff_mem.mp hmem
      obtain ⟨idx, hidx⟩ := hmem_idx bs hm
      refine ⟨[(idx, 1)], fun j => ?_⟩
      change (bspecEntry bs (cols j) : ℚ) = (1 * (U idx j : ℚ)) + 0
      rw [hU idx j, hidx, one_mul, add_zero]
    · have hget : ∀ h' : Fin 14,
          ∃ idx : Fin R, specs.getD idx.val ⟨0, 0, 0, 0, 0, 0, 0⟩ = ⟨bs.i, bs.r, bs.t, h'.val, 0, 0, 0⟩ := by
        intro h'
        have hc := List.all_eq_true.mp hcol h'.val (List.mem_range.mpr h'.isLt)
        exact hmem_idx _ (List.contains_iff_mem.mp hc)
      choose idxFn hidxFn using hget
      let q := needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩
      let coeff (h' : Fin 14) : ℚ :=
        if bs.h ≤ h'.val then
          ((h'.val.choose bs.h : ℤ) * q.num ^ (h'.val - bs.h) * (q.den : ℤ) ^ (13 - h'.val) : ℤ)
        else 0
      refine ⟨(List.finRange 14).map (fun h' => (idxFn h', coeff h')), fun j => ?_⟩
      have he := bspecEntry_eq_collapsed_sum bs.i bs.r bs.t bs.h bs.x bs.y bs.j0 (cols j)
      rw [ite_eq_right hx] at he
      have heq_case : bs = ⟨bs.i, bs.r, bs.t, bs.h, bs.x, bs.y, bs.j0⟩ := by cases bs; rfl
      conv_lhs => rw [heq_case, he]
      rw [Int.cast_sum]
      unfold combine
      rw [List.map_map, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl
      intro h' _
      change (((if bs.h ≤ h'.val then
          (h'.val.choose bs.h : ℤ) * q.num ^ (h'.val - bs.h) * (q.den : ℤ) ^ (13 - h'.val) else 0) *
          bspecEntry ⟨bs.i, bs.r, bs.t, h'.val, 0, 0, 0⟩ (cols j) : ℤ) : ℚ) =
        coeff h' * (U (idxFn h') j : ℚ)
      rw [hU (idxFn h') j, hidxFn h', Int.cast_mul]
      by_cases hh : bs.h ≤ h'.val <;> simp [coeff, hh]
  have hneed_props : ∀ a ∈ needs 5 3 13 4 2,
      a.i < 5 ∧ a.j < 3 ∧ a.d < 13 ∧ 0 < a.x := by
    intro a ha
    unfold needs at ha
    obtain ⟨x, hxR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨y, hyR, ha⟩ := List.mem_flatMap.mp ha
    by_cases hcond : 0 < x ∧ 0 < y ∧ x.Coprime y
    · rw [ite_eq_left hcond] at ha
      obtain ⟨r, hrR, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨d, hdR, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨t, _htR, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hiR, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨j, hjR, ha⟩ := List.mem_map.mp ha
      subst ha
      simp only [List.mem_range] at hiR hjR hdR hrR hxR hyR
      exact ⟨hiR, hjR, by
        have h1 : d < 13 - (4 + r) * x - 2 * y := hdR
        exact Nat.lt_of_lt_of_le h1 (Nat.sub_le_of_le_add (by omega)), hcond.1⟩
    · rw [ite_eq_right hcond] at ha; cases ha
  have hcomb_exists : ∀ a ∈ needs 5 3 13 4 2,
      ∃ l : List (Fin R × ℚ),
        ∀ j : Fin N, (intEntry 5 3 a (cols j) : ℚ) = combine l (fun i => (U i j : ℚ)) := by
    intro a ha
    obtain ⟨hi, hj, hd, hx⟩ := hneed_props a ha
    have hc := List.all_eq_true.mp hcov a ha
    dsimp only at hc
    let i_rep := if a.i < 2 then 4 - a.i else a.i
    let j_rep := if a.j = 0 then 2 else a.j
    let sgn : ℚ := if a.i < 2 then ((-1 : ℤ) ^ a.r : ℚ) else 1
    by_cases hzero : i_rep = 2 ∧ a.r % 2 = 1
    · refine ⟨[], fun j => ?_⟩
      have he := intEntry_53_eq_bern_sum a (cols j) hi hj hd hx (hpar j).1 (hpar j).2.1 (hpar j).2.2
      dsimp only at he
      rw [ite_eq_left hzero] at he
      simpa [combine] using he
    · rw [ite_eq_right hzero] at hc
      have hterm : ∀ t : Fin 5,
          ∃ l : List (Fin R × ℚ),
            ∀ j : Fin N,
              sgn * bernCoeff a.j a.d t.val *
                (bspecEntry ⟨i_rep, a.r, t.val, a.t, a.x, a.y, j_rep⟩ (cols j) : ℚ) =
                combine l (fun i => (U i j : ℚ)) := by
        intro t
        have hct := List.all_eq_true.mp hc t.val (List.mem_range.mpr t.isLt)
        by_cases hbz : bernCoeff a.j a.d t.val = 0
        · exact ⟨[], fun _ => by simp [hbz, combine]⟩
        · have hbne : (bernCoeff a.j a.d t.val == 0) = false := by simp [hbz]
          rw [hbne] at hct
          simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true] at hct
          obtain ⟨l, hl⟩ := hrow_exists ⟨i_rep, a.r, t.val, a.t, a.x, a.y, j_rep⟩
            (Nat.ne_of_gt hx) hct.symm
          refine ⟨l.map (fun p => (p.1, sgn * bernCoeff a.j a.d t.val * p.2)), fun j => ?_⟩
          rw [hl j]
          unfold combine
          have hmul : ∀ (xs : List (Fin R × ℚ)) (c : ℚ),
              c * (xs.map fun p => p.2 * (U p.1 j : ℚ)).sum =
              (xs.map fun p => c * p.2 * (U p.1 j : ℚ)).sum := by
            intro xs c
            induction xs with
            | nil => simp
            | cons p ps ih => simp [mul_add, ih, mul_assoc]
          rw [hmul, List.map_map]
          rfl
      choose lt hlt using hterm
      refine ⟨(List.finRange 5).flatMap lt, fun j => ?_⟩
      have he := intEntry_53_eq_bern_sum a (cols j) hi hj hd hx (hpar j).1 (hpar j).2.1 (hpar j).2.2
      dsimp only at he
      rw [ite_eq_right hzero] at he
      rw [he]
      have hsub : (∑ t : Fin 5, sgn * bernCoeff a.j a.d t.val *
            (bspecEntry ⟨i_rep, a.r, t.val, a.t, a.x, a.y, j_rep⟩ (cols j) : ℚ)) =
          ∑ t : Fin 5, combine (lt t) (fun i => (U i j : ℚ)) :=
        Finset.sum_congr rfl (fun t _ => hlt t j)
      rw [hsub, combine_flatMap, Fin.sum_univ_def]
  refine ⟨fun a => if h : a ∈ needs 5 3 13 4 2 then (hcomb_exists a h).choose else [], ?_⟩
  unfold homogeneousCoverCheck
  apply List.all_eq_true.mpr
  intro a ha
  apply decide_eq_true
  intro j
  dsimp only
  rw [dite_eq_left ha]
  exact (hcomb_exists a ha).choose_spec j

/-! ### 2. Balanced pairwise sparse row merging (`mergeFold`) -/

def scaleSparse (f : ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let fm := f % 1009
  if Nat.beq fm 0 then []
  else xs.filterMap fun p =>
    let v := (fm * p.2) % 1009
    if Nat.beq v 0 then none else some (p.1, v)

def mergeTwoAux : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (i, a) :: xs, (j, b) :: ys =>
    if i < j then (i, a) :: mergeTwoAux fuel xs ((j, b) :: ys)
    else if j < i then (j, b) :: mergeTwoAux fuel ((i, a) :: xs) ys
    else
      let v := (a + b) % 1009
      if Nat.beq v 0 then mergeTwoAux fuel xs ys
      else (i, v) :: mergeTwoAux fuel xs ys

def mergeTwo (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mergeTwoAux (xs.length + ys.length) xs ys

def pairMerge : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeTwo x y :: pairMerge rest

def mergeFold : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | 0, [] => []
  | 0, x :: _ => x
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | d + 1, xs => mergeFold d (pairMerge xs)

private theorem evalSparseList_cons_eq (i a k : ℕ) (xs : List (ℕ × ℕ)) :
    (evalSparseSum ((i, a) :: xs) k : ZMod 1009) =
      (if i = k then (a : ZMod 1009) else 0) + (evalSparseSum xs k : ZMod 1009) := by
  by_cases hi : i = k
  · subst hi; simp [evalSparseSum]
  · simp [evalSparseSum, beq_false_of_ne hi, hi]

private theorem evalSparseList_filterMap_scale (fm : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ) :
    (evalSparseSum (xs.filterMap fun p =>
      let v := (fm * p.2) % 1009
      if Nat.beq v 0 then none else some (p.1, v)) k : ZMod 1009) =
    (fm : ZMod 1009) * (evalSparseSum xs k : ZMod 1009) := by
  induction xs with
  | nil => simp [evalSparseSum]
  | cons p xs ih =>
    rcases p with ⟨i, a⟩
    dsimp only [List.filterMap_cons]
    rw [evalSparseList_cons_eq, mul_add, ← ih]
    by_cases hv : (fm * a) % 1009 = 0
    · rw [nat_beq_true hv]; simp only [ite_true]
      by_cases hi : i = k
      · rw [ite_eq_left hi]
        have hcast : (fm : ZMod 1009) * (a : ZMod 1009) = 0 := by
          rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          exact Nat.dvd_of_mod_eq_zero hv
        rw [hcast, zero_add]
      · rw [ite_eq_right hi, mul_zero, zero_add]
    · rw [nat_beq_false hv]; simp only [Bool.false_eq_true, ite_false]
      rw [evalSparseList_cons_eq]
      by_cases hi : i = k
      · rw [ite_eq_left hi, ite_eq_left hi, ZMod.natCast_mod, Nat.cast_mul]
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]

theorem evalSparseList_scaleSparse (f : ℕ) (xs : List (ℕ × ℕ)) (k : ℕ) :
    (evalSparseSum (scaleSparse f xs) k : ZMod 1009) =
      (f : ZMod 1009) * (evalSparseSum xs k : ZMod 1009) := by
  unfold scaleSparse
  dsimp only
  by_cases hf : f % 1009 = 0
  · rw [nat_beq_true hf]; simp only [ite_true, evalSparseSum, Nat.cast_zero]
    have h0 : (f : ZMod 1009) = 0 := (ZMod.natCast_eq_zero_iff f 1009).mpr (Nat.dvd_of_mod_eq_zero hf)
    simp [h0]
  · rw [nat_beq_false hf]; simp only [Bool.false_eq_true, ite_false]
    rw [evalSparseList_filterMap_scale, ZMod.natCast_mod]

private theorem evalSparseList_mergeTwoAux (fuel : ℕ) (xs ys : List (ℕ × ℕ))
    (hlen : xs.length + ys.length ≤ fuel) (k : ℕ) :
    (evalSparseSum (mergeTwoAux fuel xs ys) k : ZMod 1009) =
      (evalSparseSum xs k : ZMod 1009) + (evalSparseSum ys k : ZMod 1009) := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp [mergeTwoAux, evalSparseSum]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeTwoAux, evalSparseSum]
    | cons p xs' =>
      rcases p with ⟨i, a⟩
      cases ys with
      | nil => simp [mergeTwoAux, evalSparseSum]
      | cons q ys' =>
        rcases q with ⟨j, b⟩
        simp only [mergeTwoAux]
        by_cases hlt : i < j
        · rw [ite_eq_left hlt, evalSparseList_cons_eq, evalSparseList_cons_eq,
            ih xs' ((j, b) :: ys') (by simp only [List.length_cons] at hlen ⊢; omega)]
          ring
        · rw [ite_eq_right hlt]
          by_cases hgt : j < i
          · rw [ite_eq_left hgt, evalSparseList_cons_eq, evalSparseList_cons_eq (i := j),
              ih ((i, a) :: xs') ys' (by simp only [List.length_cons] at hlen ⊢; omega)]
            ring
          · have hij : i = j := by omega
            subst hij
            rw [ite_eq_right hgt]
            by_cases hv : (a + b) % 1009 = 0
            · rw [nat_beq_true hv]; simp only [ite_true]
              rw [ih xs' ys' (by simp only [List.length_cons] at hlen ⊢; omega),
                evalSparseList_cons_eq, evalSparseList_cons_eq]
              have h0 : (a : ZMod 1009) + (b : ZMod 1009) = 0 := by
                rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
                exact Nat.dvd_of_mod_eq_zero hv
              by_cases hi : i = k
              · simp only [hi, ite_true]; linear_combination -h0
              · simp only [hi, ite_false]; ring
            · rw [nat_beq_false hv]; simp only [Bool.false_eq_true, ite_false]
              rw [evalSparseList_cons_eq,
                ih xs' ys' (by simp only [List.length_cons] at hlen ⊢; omega),
                evalSparseList_cons_eq, evalSparseList_cons_eq,
                ZMod.natCast_mod, Nat.cast_add]
              by_cases hi : i = k <;> simp only [hi, ite_true, ite_false] <;> ring

theorem evalSparseList_mergeTwo (xs ys : List (ℕ × ℕ)) (k : ℕ) :
    (evalSparseSum (mergeTwo xs ys) k : ZMod 1009) =
      (evalSparseSum xs k : ZMod 1009) + (evalSparseSum ys k : ZMod 1009) :=
  evalSparseList_mergeTwoAux (xs.length + ys.length) xs ys le_rfl k

theorem evalSparseList_pairMerge (xss : List (List (ℕ × ℕ))) (k : ℕ) :
    ((pairMerge xss).map fun xs => (evalSparseSum xs k : ZMod 1009)).sum =
      (xss.map fun xs => (evalSparseSum xs k : ZMod 1009)).sum := by
  induction hlen : xss.length using Nat.strongRecOn generalizing xss with
  | _ n ih =>
    cases xss with
    | nil => simp [pairMerge]
    | cons x xs =>
      cases xs with
      | nil => simp [pairMerge]
      | cons y rest =>
        simp only [pairMerge, List.map_cons, List.sum_cons, evalSparseList_mergeTwo]
        have hr := ih rest.length (by simp only [List.length_cons] at hlen; omega) rest rfl
        rw [hr]; ring

theorem pairMerge_length_le (xss : List (List (ℕ × ℕ))) :
    (pairMerge xss).length ≤ (xss.length + 1) / 2 := by
  induction hlen : xss.length using Nat.strongRecOn generalizing xss with
  | _ n ih =>
    cases xss with
    | nil => simp [pairMerge]
    | cons x xs =>
      cases xs with
      | nil =>
        have hn : n = 1 := by simp only [List.length_singleton] at hlen; omega
        subst hn; simp [pairMerge]
      | cons y rest =>
        simp only [pairMerge, List.length_cons] at hlen ⊢
        have hr := ih rest.length (by omega) rest rfl
        omega

theorem evalSparseList_mergeFold (d : ℕ) (xss : List (List (ℕ × ℕ)))
    (hlen : xss.length ≤ 2 ^ d) (k : ℕ) :
    (evalSparseSum (mergeFold d xss) k : ZMod 1009) =
      (xss.map fun xs => (evalSparseSum xs k : ZMod 1009)).sum := by
  induction d generalizing xss with
  | zero =>
    cases xss with
    | nil => simp [mergeFold, evalSparseSum]
    | cons x xs =>
      cases xs with
      | nil => simp [mergeFold]
      | cons y rest => simp only [List.length_cons, pow_zero] at hlen; omega
  | succ d ih =>
    cases xss with
    | nil => simp [mergeFold, evalSparseSum]
    | cons x xs =>
      cases xs with
      | nil => simp [mergeFold]
      | cons y rest =>
        simp only [mergeFold]
        have hp : (pairMerge (x :: y :: rest)).length ≤ 2 ^ d := by
          have := pairMerge_length_le (x :: y :: rest)
          rw [pow_succ] at hlen
          omega
        rw [ih (pairMerge (x :: y :: rest)) hp, evalSparseList_pairMerge]

/-! ### 3. Factored `770 × 770` Bernstein-lifted LU checker and `pivot_nonzero` -/

/-- Exact `B5[t, q] = bernNat (2*q) t mod 1009` (`5 × 5` lower triangular). -/
def b5Mod (t q : ℕ) : ℕ := bernNat (2 * q) t % 1009

/-- Exact inverse `B5_inv[q, t]` mod `1009` (`5 × 5` lower triangular). -/
def b5InvMod (q t : ℕ) : ℕ :=
  match q, t with
  | 0, 0 => 1
  | 1, 0 => 1008 | 1, 1 => 757
  | 2, 0 => 631 | 2, 1 => 189 | 2, 2 => 946
  | 3, 0 => 63 | 3, 1 => 205 | 3, 2 => 536 | 3, 3 => 741
  | 4, 0 => 942 | 4, 1 => 67 | 4, 2 => 942 | 4, 3 => 67 | 4, 4 => 942
  | _, _ => 0

theorem check_b5Inv_mul_b5 :
    ((List.range 5).all fun q =>
      (List.range 5).all fun q' =>
        Nat.beq (((List.range 5).map fun t => b5InvMod q t * b5Mod t q').sum % 1009)
          (if q == q' then 1 else 0)) = true := by decide +kernel

theorem b5Inv_mul_b5 (q q' : Fin 5) :
    (∑ t : Fin 5, (b5InvMod q.val t.val : ZMod 1009) * (b5Mod t.val q'.val : ZMod 1009)) =
      if q = q' then 1 else 0 := by
  have h1 := List.all_eq_true.mp check_b5Inv_mul_b5 q.val (List.mem_range.mpr q.isLt)
  have h2 := List.all_eq_true.mp h1 q'.val (List.mem_range.mpr q'.isLt)
  have heq := Nat.beq_eq.mp h2
  have hcast := congrArg (fun m : ℕ => (m : ZMod 1009)) heq
  rw [ZMod.natCast_mod] at hcast
  have hsum : (∑ t : Fin 5, (b5InvMod q.val t.val : ZMod 1009) * (b5Mod t.val q'.val : ZMod 1009)) =
      ((((List.range 5).map fun t => b5InvMod q.val t * b5Mod t q'.val).sum : ℕ) : ZMod 1009) := by
    simp only [Fin.sum_univ_five, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_add, Nat.cast_mul, add_zero, add_assoc]
    rfl
  rw [hsum, hcast]
  by_cases h : q = q'
  · subst h; simp
  · have hb : (q.val == q'.val) = false := beq_false_of_ne (fun hv => h (Fin.ext hv))
    simp [h, hb]

/-- `tayMod5 u i r = (C(u, r) * (labelZ 5 i)^(u - r)) mod 1009`. -/
def tayMod5 (u i r : ℕ) : ℕ :=
  if r ≤ u then
    let b := intMod1009 (labelZ 5 i)
    (u.choose r % 1009) * powModFast b (u - r) % 1009
  else 0

theorem tayMod5_cast (u i r : ℕ) (hu : u < 65536) :
    (tayMod5 u i r : ZMod 1009) = ((bin u r (labelZ 5 i) : ℤ) : ZMod 1009) := by
  unfold tayMod5 bin
  by_cases hr : r ≤ u
  · rw [ite_eq_left hr, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      powModFast_sound _ (u - r) (by omega), intMod1009_sound]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  · rw [ite_eq_right hr, Nat.choose_eq_zero_of_lt (by omega : u < r)]
    simp

/-- `rowScale` of a `BRowSpec` mod `1009` (nonzero when `q.den % 1009 ≠ 0`). -/
def bRowScaleMod (bs : BRowSpec) : ℕ :=
  if bs.x = 0 then 1
  else
    let q := needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩
    powModFast (q.den % 1009) (13 - bs.h) % 1009

/-- `scaledZ` entry of a `BRowSpec` at degree `s` mod `1009`. -/
def bScaledZMod (bs : BRowSpec) (s : ℕ) : ℕ :=
  if bs.x = 0 then (if s = bs.h then 1 else 0)
  else if bs.h ≤ s then
    let q := needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩
    let zm := (intMod1009 q.num * powModFast (q.den % 1009) 1007) % 1009
    (s.choose bs.h % 1009) * powModFast zm (s - bs.h) % 1009
  else 0

theorem bRowScaleMod_ne_zero (bs : BRowSpec)
    (hden : bs.x ≠ 0 →
      (needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den % 1009 ≠ 0) :
    (bRowScaleMod bs : ZMod 1009) ≠ 0 := by
  unfold bRowScaleMod
  by_cases hx : bs.x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ZMod.natCast_mod, powModFast_sound _ (13 - bs.h) (by omega), ZMod.natCast_mod]
    apply pow_ne_zero
    intro hz
    exact hden hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 1009).mp hz))

theorem bspecEntry_mod_eq_factor (bs : BRowSpec) (m : Col 13)
    (hve : m.v % 2 = 0) (hub : m.u < 65536)
    (hden : bs.x ≠ 0 →
      (needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den % 1009 ≠ 0) :
    (bspecEntry bs m : ZMod 1009) =
      (bRowScaleMod bs : ZMod 1009) *
      (tayMod5 m.u bs.i bs.r : ZMod 1009) *
      (b5Mod bs.t (m.v / 2) : ZMod 1009) *
      (bScaledZMod bs m.s : ZMod 1009) := by
  have hbm : (b5Mod bs.t (m.v / 2) : ZMod 1009) = (bernNat m.v bs.t : ZMod 1009) := by
    unfold b5Mod
    rw [show 2 * (m.v / 2) = m.v by omega, ZMod.natCast_mod]
  rw [tayMod5_cast m.u bs.i bs.r hub, hbm]
  unfold bspecEntry bRowScaleMod bScaledZMod
  by_cases hx : bs.x = 0
  · simp only [hx, ite_true, Nat.cast_one, one_mul]
    by_cases hs : m.s = bs.h
    · simp only [hs, ite_true, Nat.cast_one, mul_one, Int.cast_mul, Int.cast_natCast]
    · simp only [hs, ite_false, Nat.cast_zero, mul_zero, Int.cast_zero]
  · simp only [hx, ite_false]
    by_cases hs : bs.h ≤ m.s
    · simp only [hs, ite_true]
      let q := needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩
      have hd_ne : (q.den : ZMod 1009) ≠ 0 := by
        intro hz
        exact hden hx (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 1009).mp hz))
      have hd_inv : (q.den : ZMod 1009) * (q.den : ZMod 1009) ^ 1007 = 1 := by
        classical
        let unitDen := Units.mk0 (q.den : ZMod 1009) hd_ne
        have hcard : Fintype.card (ZMod 1009)ˣ = 1008 := by
          rw [Fintype.card_units, ZMod.card]
        have hunit := pow_card_eq_one (x := unitDen)
        rw [hcard] at hunit
        have hpow : (q.den : ZMod 1009) ^ (1008 : ℕ) = 1 := by
          simpa only [unitDen, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
            congrArg Units.val hunit
        rw [← pow_succ']
        exact hpow
      have hpow_split : (q.den : ZMod 1009) ^ (13 - bs.h) =
          (q.den : ZMod 1009) ^ (m.s - bs.h) * (q.den : ZMod 1009) ^ (13 - m.s) := by
        have hs_add : 13 - bs.h = (m.s - bs.h) + (13 - m.s) := by
          have hm := m.bound
          omega
        calc
          _ = (q.den : ZMod 1009) ^ ((m.s - bs.h) + (13 - m.s)) :=
            congrArg (fun exponent : ℕ => (q.den : ZMod 1009) ^ exponent) hs_add
          _ = _ := pow_add _ _ _
      have hzm : (((intMod1009 q.num * powModFast (q.den % 1009) 1007) % 1009 : ℕ) : ZMod 1009) =
          (q.num : ZMod 1009) * (q.den : ZMod 1009) ^ 1007 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, intMod1009_sound, powModFast_sound _ 1007 (by decide), ZMod.natCast_mod]
      have hterm : (q.den : ZMod 1009) ^ (13 - bs.h) *
            ((q.num : ZMod 1009) * (q.den : ZMod 1009) ^ 1007) ^ (m.s - bs.h) =
          (q.num : ZMod 1009) ^ (m.s - bs.h) * (q.den : ZMod 1009) ^ (13 - m.s) := by
        rw [hpow_split, mul_pow]
        have hcancel : (q.den : ZMod 1009) ^ (m.s - bs.h) *
            ((q.den : ZMod 1009) ^ 1007) ^ (m.s - bs.h) = 1 := by
          rw [← mul_pow, hd_inv, one_pow]
        calc
          (q.den : ZMod 1009) ^ (m.s - bs.h) * (q.den : ZMod 1009) ^ (13 - m.s) *
              ((q.num : ZMod 1009) ^ (m.s - bs.h) * ((q.den : ZMod 1009) ^ 1007) ^ (m.s - bs.h))
            = ((q.den : ZMod 1009) ^ (m.s - bs.h) * ((q.den : ZMod 1009) ^ 1007) ^ (m.s - bs.h)) *
              ((q.num : ZMod 1009) ^ (m.s - bs.h) * (q.den : ZMod 1009) ^ (13 - m.s)) := by ring
          _ = (q.num : ZMod 1009) ^ (m.s - bs.h) * (q.den : ZMod 1009) ^ (13 - m.s) := by
              rw [hcancel, one_mul]
      rw [ZMod.natCast_mod (powModFast _ _), powModFast_sound _ (13 - bs.h) (by omega), ZMod.natCast_mod,
        ZMod.natCast_mod ((m.s.choose bs.h % 1009) * _), Nat.cast_mul, ZMod.natCast_mod,
        powModFast_sound _ (m.s - bs.h) (by have := m.bound; omega), hzm]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hterm' : ((needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).num : ZMod 1009) ^ (m.s - bs.h) *
            ((needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den : ZMod 1009) ^ (13 - m.s) =
          ((needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den : ZMod 1009) ^ (13 - bs.h) *
            (((needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).num : ZMod 1009) *
              ((needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den : ZMod 1009) ^ 1007) ^ (m.s - bs.h) :=
        hterm.symm
      rw [mul_assoc _ (q.num ^ (m.s - bs.h) : ZMod 1009), hterm']
      ring
    · simp [hs]

/-- Coordinates of the `770`-dimensional lifted space `(t, s, ui)` with `t < 5, s < 14, ui < 11`. -/
def liftIdx (t s ui : ℕ) : ℕ := t * 154 + s * 11 + ui

theorem liftIdx_lt {t s ui : ℕ} (ht : t < 5) (hs : s < 14) (hui : ui < 11) :
    liftIdx t s ui < 770 := by unfold liftIdx; omega

private theorem liftIdx_div {t s ui : ℕ} (hs : s < 14) (hui : ui < 11) :
    liftIdx t s ui / 154 = t ∧
    (liftIdx t s ui % 154) / 11 = s ∧
    (liftIdx t s ui % 154) % 11 = ui := by unfold liftIdx; omega

/-- Bernstein lift of a `490`-vector `x` to a `770`-vector `c`. -/
def bernLift {N : ℕ} (cols : Fin N → Col 13) (x : Fin N → ZMod 1009) (idx : Fin 770) : ZMod 1009 :=
  let t := idx.val / 154
  let rem := idx.val % 154
  let s := rem / 11
  let ui := rem % 11
  ∑ j : Fin N,
    if (cols j).s = s ∧ (cols j).u = 2 * ui then
      (b5Mod t ((cols j).v / 2) : ZMod 1009) * x j
    else 0

/-- Exact left-inverse of `bernLift`: recovers `x j` (or `0` for unsupported `(s, q, ui)`). -/
theorem b5Inv_bernLift {N : ℕ} (cols : Fin N → Col 13)
    (hpar : ∀ j : Fin N, (cols j).u % 2 = 0 ∧ (cols j).v % 2 = 0 ∧ (cols j).v ≤ 8)
    (x : Fin N → ZMod 1009) (s q ui : ℕ) (hs : s < 14) (hq : q < 5) (hui : ui < 11) :
    (∑ t : Fin 5,
      (b5InvMod q t.val : ZMod 1009) *
        bernLift cols x ⟨liftIdx t.val s ui, liftIdx_lt t.isLt hs hui⟩) =
      ∑ j : Fin N,
        if (cols j).s = s ∧ (cols j).v = 2 * q ∧ (cols j).u = 2 * ui then x j else 0 := by
  have heq_sum : (∑ t : Fin 5,
      (b5InvMod q t.val : ZMod 1009) *
        bernLift cols x ⟨liftIdx t.val s ui, liftIdx_lt t.isLt hs hui⟩) =
      ∑ j : Fin N,
        if (cols j).s = s ∧ (cols j).u = 2 * ui then
          (∑ t : Fin 5, (b5InvMod q t.val : ZMod 1009) * (b5Mod t.val ((cols j).v / 2) : ZMod 1009)) * x j
        else 0 := by
    simp only [bernLift]
    have hstep (t : Fin 5) :
        (b5InvMod q t.val : ZMod 1009) *
          (∑ j : Fin N,
            if (cols j).s = s ∧ (cols j).u = 2 * ui then
              (b5Mod t.val ((cols j).v / 2) : ZMod 1009) * x j
            else 0) =
        ∑ j : Fin N,
          if (cols j).s = s ∧ (cols j).u = 2 * ui then
            (b5InvMod q t.val : ZMod 1009) * (b5Mod t.val ((cols j).v / 2) : ZMod 1009) * x j
          else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    have hd (t : Fin 5) := liftIdx_div (t := t.val) hs hui
    conv_lhs =>
      arg 2; ext t
      simp only [(hd t).1, (hd t).2.1, (hd t).2.2]
      rw [hstep t]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · rw [← Finset.sum_mul]
    · simp
  rw [heq_sum]
  apply Finset.sum_congr rfl; intro j _
  have hqj : (cols j).v / 2 < 5 := by have := (hpar j).2.2; omega
  have hv_eq : 2 * ((cols j).v / 2) = (cols j).v := by have := (hpar j).2.1; omega
  by_cases hsu : (cols j).s = s ∧ (cols j).u = 2 * ui
  · rw [ite_eq_left hsu]
    have hbi := b5Inv_mul_b5 ⟨q, hq⟩ ⟨(cols j).v / 2, hqj⟩
    simp only at hbi
    rw [hbi]
    by_cases hqv : (cols j).v = 2 * q
    · have hfeq : (⟨q, hq⟩ : Fin 5) = ⟨(cols j).v / 2, hqj⟩ := Fin.ext (by
        change q = (cols j).v / 2; omega)
      rw [ite_eq_left hfeq, one_mul, ite_eq_left ⟨hsu.1, hqv, hsu.2⟩]
    · have hfne : (⟨q, hq⟩ : Fin 5) ≠ ⟨(cols j).v / 2, hqj⟩ := fun he => by
        have hv : q = (cols j).v / 2 := congrArg Fin.val he; omega
      rw [ite_eq_right hfne, zero_mul, ite_eq_right (fun h => hqv h.2.1)]
  · rw [ite_eq_right hsu, ite_eq_right (fun h => hsu ⟨h.1, h.2.2⟩)]

/-- Reusable identity connecting a `D_E` group sum on `bernLift` directly to the original `U` row. -/
theorem sum_bernLift_eq {N : ℕ} (cols : Fin N → Col 13)
    (hpar : ∀ j : Fin N, (cols j).u % 2 = 0 ∧ (cols j).v % 2 = 0 ∧ (cols j).v ≤ 8)
    (hub : ∀ j : Fin N, (cols j).u ≤ 20)
    (i r_u t : ℕ) (ht : t < 5) (zf : ℕ → ZMod 1009) (x : Fin N → ZMod 1009) :
    (∑ s : Fin 14, ∑ ui : Fin 11,
      (tayMod5 (2 * ui.val) i r_u : ZMod 1009) * zf s.val *
        bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) =
    ∑ j : Fin N,
      (tayMod5 (cols j).u i r_u : ZMod 1009) * zf (cols j).s *
        ((b5Mod t ((cols j).v / 2) : ZMod 1009) * x j) := by
  have hd (s : Fin 14) (ui : Fin 11) := liftIdx_div (t := t) s.isLt ui.isLt
  simp only [bernLift]
  conv_lhs =>
    arg 2; ext s; arg 2; ext ui
    simp only [(hd s ui).1, (hd s ui).2.1, (hd s ui).2.2]
    rw [Finset.mul_sum]
  have hinner (s : Fin 14) :
      (∑ ui : Fin 11, ∑ j : Fin N,
        (tayMod5 (2 * ui.val) i r_u : ZMod 1009) * zf s.val *
          (if (cols j).s = s.val ∧ (cols j).u = 2 * ui.val then
            (b5Mod t ((cols j).v / 2) : ZMod 1009) * x j else 0)) =
      ∑ j : Fin N,
        if (cols j).s = s.val then
          (tayMod5 (cols j).u i r_u : ZMod 1009) * zf s.val *
            ((b5Mod t ((cols j).v / 2) : ZMod 1009) * x j)
        else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    have huij : (cols j).u / 2 < 11 := by have := hub j; omega
    have hu_eq : 2 * ((cols j).u / 2) = (cols j).u := by have := (hpar j).1; omega
    by_cases hsj : (cols j).s = s.val
    · rw [ite_eq_left hsj]
      have hterm : ∀ ui : Fin 11,
          (tayMod5 (2 * ui.val) i r_u : ZMod 1009) * zf s.val *
            (if (cols j).s = s.val ∧ (cols j).u = 2 * ui.val then
              (b5Mod t ((cols j).v / 2) : ZMod 1009) * x j else 0) =
          if ui = ⟨(cols j).u / 2, huij⟩ then
            (tayMod5 (cols j).u i r_u : ZMod 1009) * zf s.val *
              ((b5Mod t ((cols j).v / 2) : ZMod 1009) * x j)
          else 0 := by
        intro ui
        by_cases hui : ui = ⟨(cols j).u / 2, huij⟩
        · subst hui; simp [hsj, hu_eq]
        · have hne : (cols j).u ≠ 2 * ui.val := fun he => hui (Fin.ext (by
            change ui.val = (cols j).u / 2; omega))
          rw [ite_eq_right (fun h => hne h.2), ite_eq_right hui, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    · rw [ite_eq_right hsj]
      apply Finset.sum_eq_zero; intro ui _
      rw [ite_eq_right (fun h => hsj h.1), mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hsj : (cols j).s < 14 := by have := (cols j).bound; omega
  have hterm : ∀ s : Fin 14,
      (if (cols j).s = s.val then
        (tayMod5 (cols j).u i r_u : ZMod 1009) * zf s.val *
          ((b5Mod t ((cols j).v / 2) : ZMod 1009) * x j)
      else 0) =
      if s = ⟨(cols j).s, hsj⟩ then
        (tayMod5 (cols j).u i r_u : ZMod 1009) * zf (cols j).s *
          ((b5Mod t ((cols j).v / 2) : ZMod 1009) * x j)
      else 0 := by
    intro s
    by_cases hs : s = ⟨(cols j).s, hsj⟩
    · subst hs; simp
    · have hne : (cols j).s ≠ s.val := fun he => hs (Fin.ext he.symm)
      rw [ite_eq_right hne, ite_eq_right hs]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

/-- Check `p` and `pinv` are mutual inverses on `0..m-1`. -/
def checkPermInv (m : ℕ) (p pinv : List ℕ) : Bool :=
  Nat.beq p.length m &&
  Nat.beq pinv.length m &&
  (List.range m).all fun i =>
    let pi := p.getD i m
    decide (pi < m) && Nat.beq (pinv.getD pi m) i &&
    let qi := pinv.getD i m
    decide (qi < m) && Nat.beq (p.getD qi m) i

/-- Check `L` row `i` is unit lower triangular (`idx ≤ i`, strictly sorted, diag `= 1`). -/
def checkLRow770 (i : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  isSortedLt xs &&
  xs.all (fun p => decide (p.1 ≤ i) && decide (0 < p.2 ∧ p.2 < 1009)) &&
  Nat.beq (evalSparseList xs i) 1

/-- Check `U` row `k` is upper triangular (`k ≤ col < 770`, strictly sorted, diag `≠ 0`). -/
def checkURow770 (k : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  isSortedLt xs &&
  xs.all (fun p => decide (k ≤ p.1 ∧ p.1 < 770) && decide (0 < p.2 ∧ p.2 < 1009)) &&
  !(Nat.beq (evalSparseList xs k % 1009) 0)

def makeDERow (i r_u t : ℕ) (zrow : List ℕ) : List (ℕ × ℕ) :=
  (List.range 14).flatMap fun s =>
    let zs := zrow.getD s 0 % 1009
    if Nat.beq zs 0 then []
    else (List.range 11).filterMap fun ui =>
      let v := (tayMod5 (2 * ui) i r_u * zs) % 1009
      if Nat.beq v 0 then none else some (liftIdx t s ui, v)

def makeB5InvRow (s ui q : ℕ) : List (ℕ × ℕ) :=
  (List.range (q + 1)).filterMap fun t =>
    let v := b5InvMod q t
    if Nat.beq v 0 then none else some (liftIdx t s ui, v)

/-- Check `mergeFold 9 (lRow.map (scaleSparse · uRows)) == mergeFold 8 (origMRow.map (cpermInv ·))`. -/
def checkLURowMerge (lRow : List (ℕ × ℕ)) (uRows : List (List (ℕ × ℕ)))
    (cpermInv : List ℕ) (origMRow : List (ℕ × ℕ)) : Bool :=
  let lhs := mergeFold 9 (lRow.map fun p => scaleSparse p.2 (uRows.getD p.1 []))
  let rhs := mergeFold 8 (origMRow.map fun p => [(cpermInv.getD p.1 770, p.2 % 1009)])
  lhs == rhs

private theorem evalSparseList_append (xs ys : List (ℕ × ℕ)) (k : ℕ) :
    evalSparseSum (xs ++ ys) k = evalSparseSum xs k + evalSparseSum ys k := by
  induction xs with
  | nil => simp [evalSparseSum]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, evalSparseSum, ih]
    omega

private theorem evalSparseList_flatMap {α : Type*} (xs : List α) (f : α → List (ℕ × ℕ)) (k : ℕ) :
    evalSparseSum (xs.flatMap f) k = (xs.map fun x => evalSparseSum (f x) k).sum := by
  induction xs with
  | nil => simp [evalSparseSum]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, evalSparseList_append, ih]

theorem evalSparseList_makeDERow (i r_u t : ℕ) (_ht : t < 5) (zrow : List ℕ) (c : Fin 770) :
    (evalSparseSum (makeDERow i r_u t zrow) c.val : ZMod 1009) =
      if c.val / 154 = t then
        (tayMod5 (2 * ((c.val % 154) % 11)) i r_u : ZMod 1009) *
          (zrow.getD ((c.val % 154) / 11) 0 : ZMod 1009)
      else 0 := by
  unfold makeDERow
  rw [evalSparseList_flatMap, Nat.cast_list_sum, List.map_map]
  let sc := (c.val % 154) / 11
  let uic := (c.val % 154) % 11
  have hsc : sc < 14 := by omega
  have huic : uic < 11 := by omega
  have hinner (s : ℕ) (hs14 : s < 14) :
      (evalSparseSum ((List.range 11).filterMap fun ui =>
        if Nat.beq ((tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009) 0 = true then none
        else some (liftIdx t s ui, (tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009)) c.val : ZMod 1009) =
      if c.val / 154 = t ∧ s = sc then
        (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
      else 0 := by
    have hfm : ∀ (us : List ℕ),
        (evalSparseSum (us.filterMap fun ui =>
          if Nat.beq ((tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009) 0 = true then none
          else some (liftIdx t s ui, (tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009)) c.val : ZMod 1009) =
        (us.map fun ui =>
          if liftIdx t s ui = c.val then
            (tayMod5 (2 * ui) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
          else 0).sum := by
      intro us
      induction us with
      | nil => simp [evalSparseSum]
      | cons u us ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases hv : (tayMod5 (2 * u) i r_u * (zrow.getD s 0 % 1009)) % 1009 = 0
        · rw [nat_beq_true hv]; simp only [ite_true, ih]
          have h0 : (tayMod5 (2 * u) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009) = 0 := by
            rw [← ZMod.natCast_mod (zrow.getD s 0) 1009, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact Nat.dvd_of_mod_eq_zero hv
          by_cases hl : liftIdx t s u = c.val
          · rw [ite_eq_left hl, h0, zero_add]
          · rw [ite_eq_right hl, zero_add]
        · rw [nat_beq_false hv]; simp only [Bool.false_eq_true, ite_false]
          rw [evalSparseList_cons_eq, ih]
          by_cases hl : liftIdx t s u = c.val
          · rw [ite_eq_left hl, ite_eq_left hl, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
          · rw [ite_eq_right hl, ite_eq_right hl]
    rw [hfm]
    have hsingle : ∀ u ∈ List.range 11,
        (if liftIdx t s u = c.val then
          (tayMod5 (2 * u) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
        else 0) =
        if c.val / 154 = t ∧ s = sc ∧ u = uic then
          (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
        else 0 := by
      intro u hu
      have hu11 : u < 11 := List.mem_range.mp hu
      by_cases hcond : c.val / 154 = t ∧ s = sc ∧ u = uic
      · have hl : liftIdx t s u = c.val := by unfold liftIdx; omega
        rw [ite_eq_left hl, ite_eq_left hcond, hcond.2.2]
      · have hl : liftIdx t s u ≠ c.val := by
          intro heq; apply hcond; unfold liftIdx at heq; omega
        rw [ite_eq_right hl, ite_eq_right hcond]
    rw [List.map_congr_left hsingle, ← List.sum_toFinset _ List.nodup_range]
    simp only [List.toFinset_range]
    by_cases hts : c.val / 154 = t ∧ s = sc
    · rw [ite_eq_left hts]
      have : ∀ u ∈ Finset.range 11,
          (if c.val / 154 = t ∧ s = sc ∧ u = uic then
            (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
          else 0) =
          if u = uic then (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
          else 0 := by
        intro u _; simp [hts.1, hts.2]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [huic]
    · rw [ite_eq_right hts]
      apply Finset.sum_eq_zero; intro u _
      have : ¬(c.val / 154 = t ∧ s = sc ∧ u = uic) := fun h => hts ⟨h.1, h.2.1⟩
      simp [this]
  have hcongr : ∀ s ∈ List.range 14,
      ((Function.comp (fun m : ℕ => (m : ZMod 1009)) fun s =>
        evalSparseSum (if Nat.beq (zrow.getD s 0 % 1009) 0 = true then []
          else (List.range 11).filterMap fun ui =>
            if Nat.beq ((tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009) 0 = true then none
            else some (liftIdx t s ui, (tayMod5 (2 * ui) i r_u * (zrow.getD s 0 % 1009)) % 1009)) c.val) s) =
      if c.val / 154 = t ∧ s = sc then
        (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
      else 0 := by
    intro s hs
    have hs14 : s < 14 := List.mem_range.mp hs
    dsimp only [Function.comp_apply]
    by_cases hzs : zrow.getD s 0 % 1009 = 0
    · rw [nat_beq_true hzs]; simp only [ite_true, evalSparseSum, Nat.cast_zero]
      have hz0 : (zrow.getD s 0 : ZMod 1009) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 1009).mpr (Nat.dvd_of_mod_eq_zero hzs)
      by_cases hts : c.val / 154 = t ∧ s = sc
      · rw [ite_eq_left hts, hz0, mul_zero]
      · rw [ite_eq_right hts]
    · rw [nat_beq_false hzs]; simp only [Bool.false_eq_true, ite_false]
      exact hinner s hs14
  rw [List.map_congr_left hcongr, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  by_cases hct : c.val / 154 = t
  · rw [ite_eq_left hct]
    have : ∀ s ∈ Finset.range 14,
        (if c.val / 154 = t ∧ s = sc then
          (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD s 0 : ZMod 1009)
        else 0) =
        if s = sc then (tayMod5 (2 * uic) i r_u : ZMod 1009) * (zrow.getD sc 0 : ZMod 1009)
        else 0 := by
      intro s _; by_cases hss : s = sc <;> simp [hct, hss]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hsc)]
  · rw [ite_eq_right hct]
    apply Finset.sum_eq_zero; intro s _
    exact ite_eq_right (fun h => hct h.1)

theorem evalSparseList_makeB5InvRow (s ui q : ℕ) (hs : s < 14) (hui : ui < 11) (hq : q < 5)
    (c : Fin 770) :
    (evalSparseSum (makeB5InvRow s ui q) c.val : ZMod 1009) =
      if (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui then
        (b5InvMod q (c.val / 154) : ZMod 1009)
      else 0 := by
  unfold makeB5InvRow
  have hfm : ∀ (ts : List ℕ),
      (evalSparseSum (ts.filterMap fun t =>
        if Nat.beq (b5InvMod q t) 0 = true then none else some (liftIdx t s ui, b5InvMod q t)) c.val : ZMod 1009) =
      (ts.map fun t => if liftIdx t s ui = c.val then (b5InvMod q t : ZMod 1009) else 0).sum := by
    intro ts
    induction ts with
    | nil => simp [evalSparseSum]
    | cons t ts ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hv : b5InvMod q t = 0
      · rw [nat_beq_true hv]; simp only [ite_true, ih, hv, Nat.cast_zero, ite_self, zero_add]
      · rw [nat_beq_false hv]; simp only [Bool.false_eq_true, ite_false]
        rw [evalSparseList_cons_eq, ih]
  rw [hfm]
  have hcongr : ∀ t ∈ List.range (q + 1),
      (if liftIdx t s ui = c.val then (b5InvMod q t : ZMod 1009) else 0) =
      if (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui ∧ t = c.val / 154 then
        (b5InvMod q (c.val / 154) : ZMod 1009)
      else 0 := by
    intro t _
    by_cases hcond : (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui ∧ t = c.val / 154
    · have hl : liftIdx t s ui = c.val := by unfold liftIdx; omega
      rw [ite_eq_left hl, ite_eq_left hcond, hcond.2.2]
    · have hl : liftIdx t s ui ≠ c.val := by
        intro heq; apply hcond; unfold liftIdx at heq; omega
      rw [ite_eq_right hl, ite_eq_right hcond]
  rw [List.map_congr_left hcongr, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  by_cases hsu : (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui
  · rw [ite_eq_left hsu]
    have : ∀ t ∈ Finset.range (q + 1),
        (if (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui ∧ t = c.val / 154 then
          (b5InvMod q (c.val / 154) : ZMod 1009)
        else 0) =
        if t = c.val / 154 then (b5InvMod q (c.val / 154) : ZMod 1009) else 0 := by
      intro t _; simp [hsu.1, hsu.2]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    by_cases hle : c.val / 154 < q + 1
    · simp [hle]
    · simp only [Finset.mem_range, hle, ite_false]
      have h0 : b5InvMod q (c.val / 154) = 0 := by
        have hcheck : ((List.range 5).all fun q' =>
          (List.range 5).all fun t' =>
            if q' < t' then Nat.beq (b5InvMod q' t') 0 else true) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck q (List.mem_range.mpr hq)
        have h2 := List.all_eq_true.mp h1 (c.val / 154) (List.mem_range.mpr (by omega))
        rw [ite_eq_left (by omega)] at h2
        exact Nat.beq_eq.mp h2
      simp [h0]
  · rw [ite_eq_right hsu]
    apply Finset.sum_eq_zero; intro t _
    exact ite_eq_right (fun h => hsu ⟨h.1, h.2.1⟩)

/-- Soundness of `checkLURowMerge`: links `mergeFold` directly to the matrix entry `(L * U) i c`. -/
theorem checkLURowMerge_sound
    (lRow : List (ℕ × ℕ)) (hl : lRow.length ≤ 512)
    (uRows : List (List (ℕ × ℕ)))
    (hUs : ∀ p ∈ lRow, isSortedLt (uRows.getD p.1 []) = true)
    (cperm cpermInv : List ℕ) (hcp : checkPermInv 770 cperm cpermInv = true)
    (origMRow : List (ℕ × ℕ)) (hm : origMRow.length ≤ 256)
    (hmb : ∀ p ∈ origMRow, p.1 < 770)
    (hchk : checkLURowMerge lRow uRows cpermInv origMRow = true)
    (c : Fin 770) :
    (lRow.map fun p => (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum =
      (evalSparseSum origMRow (cperm.getD c.val 770) : ZMod 1009) := by
  simp only [checkLURowMerge, beq_iff_eq] at hchk
  have h1 := evalSparseList_mergeFold 9 (lRow.map fun p => scaleSparse p.2 (uRows.getD p.1 []))
    (by simp; omega) c.val
  have h2 := evalSparseList_mergeFold 8 (origMRow.map fun p => [(cpermInv.getD p.1 770, p.2 % 1009)])
    (by simp; omega) c.val
  rw [hchk] at h1
  have heq := h1.symm.trans h2
  have hlhs : ((lRow.map fun p => scaleSparse p.2 (uRows.getD p.1 [])).map
      fun xs => (evalSparseSum xs c.val : ZMod 1009)).sum =
      (lRow.map fun p => (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum := by
    rw [List.map_map]
    congr 1; apply List.map_congr_left; intro p hp
    rw [Function.comp_apply, evalSparseList_scaleSparse,
      evalSparseSum_eq_evalSparseList_of_sorted _ (hUs p hp)]
  have hcp_inv : ∀ j : ℕ, j < 770 → (cpermInv.getD j 770 = c.val ↔ j = cperm.getD c.val 770) := by
    intro j hj
    simp only [checkPermInv, Bool.and_eq_true, Nat.beq_eq] at hcp
    have hcj := List.all_eq_true.mp hcp.2 j (List.mem_range.mpr hj)
    have hcc := List.all_eq_true.mp hcp.2 c.val (List.mem_range.mpr c.isLt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcj hcc
    constructor
    · intro h
      have := hcj.2.2
      rw [h] at this
      exact this.symm
    · intro h
      rw [h]
      exact hcc.1.2
  have hrhs : ((origMRow.map fun p => [(cpermInv.getD p.1 770, p.2 % 1009)]).map
      fun xs => (evalSparseSum xs c.val : ZMod 1009)).sum =
      (evalSparseSum origMRow (cperm.getD c.val 770) : ZMod 1009) := by
    rw [List.map_map]
    have hgo : ∀ (ms : List (ℕ × ℕ)), (∀ p ∈ ms, p.1 < 770) →
        (ms.map (Function.comp (fun xs => (evalSparseSum xs c.val : ZMod 1009))
          fun p => [(cpermInv.getD p.1 770, p.2 % 1009)])).sum =
        (evalSparseSum ms (cperm.getD c.val 770) : ZMod 1009) := by
      intro ms hms
      induction ms with
      | nil => simp [evalSparseSum]
      | cons p ps ih =>
        rcases p with ⟨j, v⟩
        have hj : j < 770 := hms (j, v) (by simp)
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        rw [ih (fun q hq => hms q (by simp [hq])), evalSparseList_cons_eq, evalSparseList_cons_eq]
        simp only [evalSparseSum, Nat.cast_zero, add_zero, ZMod.natCast_mod]
        have hiff := hcp_inv j hj
        by_cases h1 : cpermInv.getD j 770 = c.val
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
    exact hgo origMRow hmb
  rw [← hlhs, heq, hrhs]

private theorem sum_evalSparseList_mul {m : ℕ} (f : ℕ → ZMod 1009) (xs : List (ℕ × ℕ))
    (hb : ∀ p ∈ xs, p.1 < m) :
    (∑ k : Fin m, (evalSparseSum xs k.val : ZMod 1009) * f k.val) =
    (xs.map fun p => (p.2 : ZMod 1009) * f p.1).sum := by
  induction xs with
  | nil => simp [evalSparseSum]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have ha : a < m := hb (a, b) (by simp)
    have hxs_b : ∀ q ∈ xs, q.1 < m := fun q hq => hb q (by simp [hq])
    simp only [List.map_cons, List.sum_cons]
    rw [← ih hxs_b]
    have hstep : ∀ k : Fin m,
        (evalSparseSum ((a, b) :: xs) k.val : ZMod 1009) * f k.val =
        (if k = ⟨a, ha⟩ then (b : ZMod 1009) * f a else 0) +
        (evalSparseSum xs k.val : ZMod 1009) * f k.val := by
      intro k
      rw [evalSparseList_cons_eq, add_mul]
      congr 1
      by_cases hk : k = ⟨a, ha⟩
      · rw [hk, ite_eq_left rfl, ite_eq_left rfl]
      · have hne : a ≠ k.val := fun he => hk (Fin.ext he.symm)
        rw [ite_eq_right hne, ite_eq_right hk, zero_mul]
    rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_add_distrib]
    have hite : (∑ k : Fin m, if k = ⟨a, ha⟩ then (b : ZMod 1009) * f a else 0) =
        (b : ZMod 1009) * f a := by
      have h := Finset.sum_ite_eq' (s := (Finset.univ : Finset (Fin m))) (a := ⟨a, ha⟩)
        (b := fun _ => (b : ZMod 1009) * f a)
      rw [h, ite_eq_left (Finset.mem_univ _)]
    rw [hite]

/-- Triangular forward/backward substitution: zero `Matrix.det`, zero `Matrix.inv`. -/
theorem zero_of_lu_770
    (M : Matrix (Fin 770) (Fin 770) (ZMod 1009))
    (rperm cperm : Equiv.Perm (Fin 770))
    (lRows uRows : List (List (ℕ × ℕ)))
    (hLchk : ∀ i : Fin 770, checkLRow770 i.val (lRows.getD i.val []) = true)
    (hUchk : ∀ k : Fin 770, checkURow770 k.val (uRows.getD k.val []) = true)
    (hLU : ∀ (i c : Fin 770),
      (((lRows.getD i.val []).map fun p =>
        (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum) =
      M (rperm i) (cperm c))
    (v : Fin 770 → ZMod 1009) (hv : M *ᵥ v = 0) : v = 0 := by
  let w : Fin 770 → ZMod 1009 := fun c => v (cperm c)
  let u : Fin 770 → ZMod 1009 := fun k =>
    ∑ c : Fin 770, (evalSparseList (uRows.getD k.val []) c.val : ZMod 1009) * w c
  -- Step 1: for every i, ∑ k, L i k * u k = 0
  have hLu_zero (i : Fin 770) :
      (∑ k : Fin 770, (evalSparseSum (lRows.getD i.val []) k.val : ZMod 1009) * u k) = 0 := by
    have hcL := hLchk i
    simp only [checkLRow770, Bool.and_eq_true] at hcL
    have hbnd : ∀ p ∈ lRows.getD i.val [], p.1 < 770 := fun p hp => by
      have := of_decide_eq_true ((Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp hcL.1.2 p hp)).1; omega
    have h1 : (∑ k : Fin 770, (evalSparseSum (lRows.getD i.val []) k.val : ZMod 1009) * u k) =
        ∑ c : Fin 770,
          (∑ k : Fin 770, (evalSparseSum (lRows.getD i.val []) k.val : ZMod 1009) *
            (evalSparseList (uRows.getD k.val []) c.val : ZMod 1009)) * w c := by
      simp only [u, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro k _; ring
    rw [h1]
    have h2 (c : Fin 770) :
        (∑ k : Fin 770, (evalSparseSum (lRows.getD i.val []) k.val : ZMod 1009) *
          (evalSparseList (uRows.getD k.val []) c.val : ZMod 1009)) = M (rperm i) (cperm c) := by
      rw [sum_evalSparseList_mul (fun k => (evalSparseList (uRows.getD k []) c.val : ZMod 1009)) _ hbnd]
      exact hLU i c
    simp_rw [h2]
    have hr := congrFun hv (rperm i)
    change (∑ j : Fin 770, M (rperm i) j * v j) = 0 at hr
    exact (Equiv.sum_comp cperm (fun j : Fin 770 => M (rperm i) j * v j)).trans hr
  -- Step 2: forward substitution gives u i = 0 for all i
  have hu_zero : ∀ n : ℕ, ∀ i : Fin 770, i.val = n → u i = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i hi
      have hcL := hLchk i
      simp only [checkLRow770, Bool.and_eq_true, Nat.beq_eq] at hcL
      have hdiag : (evalSparseSum (lRows.getD i.val []) i.val : ZMod 1009) = 1 := by
        rw [evalSparseSum_eq_evalSparseList_of_sorted _ hcL.1.1, hcL.2, Nat.cast_one]
      have hz := hLu_zero i
      have honly : ∀ k : Fin 770,
          (evalSparseSum (lRows.getD i.val []) k.val : ZMod 1009) * u k =
          if k = i then u i else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; rw [ite_eq_left rfl, hdiag, one_mul]
        · rw [ite_eq_right hki]
          by_cases hlt : k.val < i.val
          · rw [ih k.val (by omega) k rfl, mul_zero]
          · have hgt : i.val < k.val := by
              have : k.val ≠ i.val := fun he => hki (Fin.ext he); omega
            have hne_all : ∀ p ∈ lRows.getD i.val [], p.1 ≠ k.val := fun p hp => by
              have := of_decide_eq_true ((Bool.and_eq_true _ _).mp
                (List.all_eq_true.mp hcL.1.2 p hp)).1; omega
            rw [evalSparseSum_eq_zero_of_all_ne _ _ hne_all, Nat.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun k _ => honly k)] at hz
      have hite : (∑ k : Fin 770, if k = i then u i else 0) = u i := by
        rw [Finset.sum_ite_eq' Finset.univ i (fun _ => u i), ite_eq_left (Finset.mem_univ _)]
      exact hite.symm.trans hz
  -- Step 3: backward substitution gives w k = 0 for all k
  have hw_zero : ∀ d : ℕ, ∀ k : Fin 770, 769 - k.val = d → w k = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro k hk
      have hcU := hUchk k
      simp only [checkURow770, Bool.and_eq_true, Bool.not_eq_true'] at hcU
      have hdiag_ne : (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009) ≠ 0 := by
        intro hz
        have hval : (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009).val = 0 := by rw [hz]; rfl
        rw [ZMod.val_natCast] at hval
        have hcU2 := hcU.2
        rw [nat_beq_true hval] at hcU2
        exact Bool.noConfusion hcU2
      have hz : (∑ c : Fin 770, (evalSparseList (uRows.getD k.val []) c.val : ZMod 1009) * w c) = 0 :=
        hu_zero k.val k rfl
      have honly : ∀ c : Fin 770,
          (evalSparseList (uRows.getD k.val []) c.val : ZMod 1009) * w c =
          if c = k then (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009) * w k else 0 := by
        intro c
        by_cases hck : c = k
        · subst hck; rw [ite_eq_left rfl]
        · rw [ite_eq_right hck]
          by_cases hgt : k.val < c.val
          · rw [ih (769 - c.val) (by omega) c rfl, mul_zero]
          · have hlt : c.val < k.val := by
              have : c.val ≠ k.val := fun he => hck (Fin.ext he); omega
            have hne_all : ∀ p ∈ uRows.getD k.val [], p.1 ≠ c.val := fun p hp => by
              have := of_decide_eq_true ((Bool.and_eq_true _ _).mp
                (List.all_eq_true.mp hcU.1.2 p hp)).1; omega
            rw [← evalSparseSum_eq_evalSparseList_of_sorted _ hcU.1.1,
              evalSparseSum_eq_zero_of_all_ne _ _ hne_all, Nat.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun c _ => honly c)] at hz
      have hite : (∑ c : Fin 770, if c = k then
          (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009) * w k else 0) =
          (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009) * w k := by
        rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (evalSparseList (uRows.getD k.val []) k.val : ZMod 1009) * w k),
          ite_eq_left (Finset.mem_univ _)]
      exact (mul_eq_zero.mp (hite.symm.trans hz)).resolve_left hdiag_ne
  ext j
  have h := hw_zero (769 - (cperm.symm j).val) (cperm.symm j) rfl
  simpa [w, Equiv.apply_symm_apply] using h

/-- Direct kernel check on the `490`-vector `zList` via its Bernstein lift `c = B_lift zList`. -/
def computeBernLiftList (colsL : List (Col 13)) (zList : List ℕ) : List ℕ :=
  let pairs := (List.zip colsL zList).filter fun p => !(Nat.beq (p.2 % 1009) 0)
  (List.range 5).flatMap fun t =>
  (List.range 14).flatMap fun s =>
  (List.range 11).map fun ui =>
    (pairs.foldl (fun acc p =>
      if p.1.s == s && p.1.u == 2 * ui then
        (acc + b5Mod t (p.1.v / 2) * (p.2 % 1009)) % 1009
      else acc) 0)

def dotGroupZ (i r_u t : ℕ) (zrow : List ℕ) (cList : List ℕ) : ℕ :=
  (List.range 14).foldl (fun accS s =>
    let zs := zrow.getD s 0 % 1009
    if Nat.beq zs 0 then accS
    else
      (accS + zs * (List.range 11).foldl (fun accU ui =>
        let tv := tayMod5 (2 * ui) i r_u
        if Nat.beq tv 0 then accU
        else (accU + tv * cList.getD (liftIdx t s ui) 0) % 1009) 0) % 1009) 0

def evalBernLiftCheck (colsL : List (Col 13)) (zList cList : List ℕ) : Bool :=
  Nat.beq cList.length 770 &&
  (computeBernLiftList colsL zList == cList)

theorem bernLift_eq_cList {N : ℕ} (colsL : List (Col 13)) (hclen : colsL.length = N)
    (zList cList : List ℕ) (hzlen : zList.length = N)
    (hchk : evalBernLiftCheck colsL zList cList = true)
    (idx : Fin 770) :
    bernLift (fun j : Fin N => colsL.getD j.val ⟨0, 0, 0, Nat.zero_le 13⟩)
      (fun j : Fin N => (zList.getD j.val 0 : ZMod 1009)) idx =
      (cList.getD idx.val 0 : ZMod 1009) := by
  simp only [evalBernLiftCheck, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
  rw [← hchk.2]
  have hfold : ∀ (ps : List (Col 13 × ℕ)) (acc t s ui : ℕ),
      ((ps.foldl (fun a p =>
        if p.1.s == s && p.1.u == 2 * ui then
          (a + b5Mod t (p.1.v / 2) * (p.2 % 1009)) % 1009
        else a) acc : ℕ) : ZMod 1009) =
      (acc : ZMod 1009) +
        (ps.map fun p =>
          if p.1.s = s ∧ p.1.u = 2 * ui then
            (b5Mod t (p.1.v / 2) : ZMod 1009) * (p.2 : ZMod 1009)
          else 0).sum := by
    intro ps acc t s ui
    induction ps generalizing acc with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      by_cases h : p.1.s = s ∧ p.1.u = 2 * ui
      · have hb : (p.1.s == s && p.1.u == 2 * ui) = true := by simp [h.1, h.2]
        rw [hb, ite_eq_left h]
        simp only [ite_true, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
        ring
      · have hb : (p.1.s == s && p.1.u == 2 * ui) = false := by
          by_cases h1 : p.1.s = s
          · have h2 : p.1.u ≠ 2 * ui := fun he => h ⟨h1, he⟩
            simp [h1, h2]
          · simp [h1]
        rw [hb, ite_eq_right h]
        simp only [Bool.false_eq_true, ite_false, zero_add]
  have hfilt : ∀ (ps : List (Col 13 × ℕ)) (t s ui : ℕ),
      ((ps.filter fun p => !(Nat.beq (p.2 % 1009) 0)).map fun p =>
        if p.1.s = s ∧ p.1.u = 2 * ui then
          (b5Mod t (p.1.v / 2) : ZMod 1009) * (p.2 : ZMod 1009)
        else 0).sum =
      (ps.map fun p =>
        if p.1.s = s ∧ p.1.u = 2 * ui then
          (b5Mod t (p.1.v / 2) : ZMod 1009) * (p.2 : ZMod 1009)
        else 0).sum := by
    intro ps t s ui
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hv : p.2 % 1009 = 0
      · rw [nat_beq_true hv]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
        have h0 : (p.2 : ZMod 1009) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 1009).mpr (Nat.dvd_of_mod_eq_zero hv)
        split_ifs <;> simp [h0]
      · rw [nat_beq_false hv]
        simp only [Bool.not_false, ite_true, List.map_cons, List.sum_cons, ih]
  have hfm_get : ∀ (l n : ℕ) (f : ℕ → List ℕ),
      (∀ i, i < n → (f i).length = l) →
      ∀ q r, q < n → r < l →
      ((List.range n).flatMap f).getD (q * l + r) 0 = (f q).getD r 0 := by
    intro l n f hf q r hq hr
    have hgen : ∀ (k start : ℕ),
        (∀ i, start ≤ i → i < start + k → (f i).length = l) →
        ∀ q' r', q' < k → r' < l →
        (((List.range k).map (start + ·)).flatMap f).getD (q' * l + r') 0 = (f (start + q')).getD r' 0 := by
      intro k
      induction k with
      | zero => intro _ _ q' _ hq'; omega
      | succ k ih =>
        intro start hfs q' r' hq' hr'
        rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
        simp only [add_zero]
        have hlen0 : (f start).length = l := hfs start le_rfl (by omega)
        cases q' with
        | zero =>
          simp only [zero_mul, zero_add]
          exact List.getD_append _ _ _ _ (by omega)
        | succ q'' =>
          have hge : l ≤ (q'' + 1) * l + r' := by rw [Nat.add_mul, one_mul]; omega
          rw [List.getD_append_right _ _ _ _ (by omega)]
          have hsub : (q'' + 1) * l + r' - (f start).length = q'' * l + r' := by
            rw [hlen0, Nat.add_mul, one_mul]; omega
          rw [hsub, List.map_map]
          have heq_list : (List.range k).map ((start + ·) ∘ Nat.succ) =
              (List.range k).map ((start + 1) + ·) := by
            apply List.map_congr_left; intro x _; simp [Function.comp]; omega
          rw [heq_list]
          have := ih (start + 1) (fun i h1 h2 => hfs i (by omega) (by omega)) q'' r' (by omega) hr'
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    have := hgen n 0 (fun i _ h2 => hf i (by omega)) q r hq hr
    simpa using this
  let t := idx.val / 154
  let s := (idx.val % 154) / 11
  let ui := (idx.val % 154) % 11
  have ht : t < 5 := by omega
  have hs : s < 14 := by omega
  have hui : ui < 11 := by omega
  have hidx_eq : idx.val = liftIdx t s ui := by unfold liftIdx; omega
  have hget : (computeBernLiftList colsL zList).getD (liftIdx t s ui) 0 =
      ((List.zip colsL zList).filter fun p => !(Nat.beq (p.2 % 1009) 0)).foldl (fun a p =>
        if p.1.s == s && p.1.u == 2 * ui then
          (a + b5Mod t (p.1.v / 2) * (p.2 % 1009)) % 1009
        else a) 0 := by
    unfold computeBernLiftList
    have h1 := hfm_get 154 5 (fun t' => (List.range 14).flatMap fun s' =>
        (List.range 11).map fun ui' =>
          ((List.zip colsL zList).filter fun p => !(Nat.beq (p.2 % 1009) 0)).foldl (fun a p =>
            if p.1.s == s' && p.1.u == 2 * ui' then
              (a + b5Mod t' (p.1.v / 2) * (p.2 % 1009)) % 1009
            else a) 0) (by intro t' _; simp [List.length_flatMap]) t (s * 11 + ui) ht (by omega)
    have h2 := hfm_get 11 14 (fun s' =>
        (List.range 11).map fun ui' =>
          ((List.zip colsL zList).filter fun p => !(Nat.beq (p.2 % 1009) 0)).foldl (fun a p =>
            if p.1.s == s' && p.1.u == 2 * ui' then
              (a + b5Mod t (p.1.v / 2) * (p.2 % 1009)) % 1009
            else a) 0) (by intro s' _; simp) s ui hs hui
    unfold liftIdx
    rw [show t * 154 + s * 11 + ui = t * 154 + (s * 11 + ui) by omega, h1, h2]
    rw [List.getD_eq_getElem _ _ (by simp [hui])]
    simp [List.getElem_map, List.getElem_range]
  rw [hidx_eq, hget, hfold, Nat.cast_zero, zero_add, hfilt]
  unfold bernLift
  have hd := liftIdx_div (t := t) hs hui
  simp only [hidx_eq, hd.1, hd.2.1, hd.2.2]
  have hzip_sum : ∀ (cs : List (Col 13)) (zs : List ℕ) (M : ℕ),
      cs.length = M → zs.length = M →
      (∑ j : Fin M,
        if (cs.getD j.val ⟨0, 0, 0, Nat.zero_le 13⟩).s = s ∧
           (cs.getD j.val ⟨0, 0, 0, Nat.zero_le 13⟩).u = 2 * ui then
          (b5Mod t ((cs.getD j.val ⟨0, 0, 0, Nat.zero_le 13⟩).v / 2) : ZMod 1009) *
            (zs.getD j.val 0 : ZMod 1009)
        else 0) =
      ((List.zip cs zs).map fun p =>
        if p.1.s = s ∧ p.1.u = 2 * ui then
          (b5Mod t (p.1.v / 2) : ZMod 1009) * (p.2 : ZMod 1009)
        else 0).sum := by
    intro cs zs M
    induction M generalizing cs zs with
    | zero =>
      intro hc hz
      cases cs with
      | nil => cases zs with | nil => simp | cons _ _ => simp at hz
      | cons _ _ => simp at hc
    | succ M ih =>
      intro hc hz
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        cases zs with
        | nil => simp at hz
        | cons z zs =>
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
            List.zip_cons_cons, List.map_cons, List.sum_cons]
          congr 1
          exact ih cs zs (by simpa using hc) (by simpa using hz)
  exact hzip_sum colsL zList N hclen hzlen

theorem dotGroupZ_sound (i r_u t : ℕ) (ht : t < 5) (zrow cList : List ℕ)
    (c : Fin 770 → ZMod 1009) (hc : ∀ idx : Fin 770, (cList.getD idx.val 0 : ZMod 1009) = c idx) :
    (dotGroupZ i r_u t zrow cList : ZMod 1009) =
      ∑ s : Fin 14, ∑ ui : Fin 11,
        (tayMod5 (2 * ui.val) i r_u : ZMod 1009) * (zrow.getD s.val 0 : ZMod 1009) *
          c ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩ := by
  have hfoldU : ∀ (us : List ℕ) (acc s : ℕ) (hs : s < 14),
      ((us.foldl (fun a ui =>
        let tv := tayMod5 (2 * ui) i r_u
        if Nat.beq tv 0 then a
        else (a + tv * cList.getD (liftIdx t s ui) 0) % 1009) acc : ℕ) : ZMod 1009) =
      (acc : ZMod 1009) +
        (us.map fun ui =>
          (tayMod5 (2 * ui) i r_u : ZMod 1009) * (cList.getD (liftIdx t s ui) 0 : ZMod 1009)).sum := by
    intro us acc s _
    induction us generalizing acc with
    | nil => simp
    | cons u us ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases htv : tayMod5 (2 * u) i r_u = 0
      · rw [nat_beq_true htv]; simp [htv]
      · rw [nat_beq_false htv]
        simp only [Bool.false_eq_true, ite_false, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
        ring
  have hfoldS : ∀ (ss : List ℕ) (acc : ℕ),
      (∀ s ∈ ss, s < 14) →
      ((ss.foldl (fun accS s =>
        let zs := zrow.getD s 0 % 1009
        if Nat.beq zs 0 then accS
        else
          (accS + zs * (List.range 11).foldl (fun accU ui =>
            let tv := tayMod5 (2 * ui) i r_u
            if Nat.beq tv 0 then accU
            else (accU + tv * cList.getD (liftIdx t s ui) 0) % 1009) 0) % 1009) acc : ℕ) : ZMod 1009) =
      (acc : ZMod 1009) +
        (ss.map fun s =>
          (zrow.getD s 0 : ZMod 1009) *
            ((List.range 11).map fun ui =>
              (tayMod5 (2 * ui) i r_u : ZMod 1009) * (cList.getD (liftIdx t s ui) 0 : ZMod 1009)).sum).sum := by
    intro ss acc hss
    induction ss generalizing acc with
    | nil => simp
    | cons s ss ih =>
      have hs14 : s < 14 := hss s (by simp)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ (fun v hv => hss v (by simp [hv]))]
      by_cases hzs : zrow.getD s 0 % 1009 = 0
      · rw [nat_beq_true hzs]
        have h0 : (zrow.getD s 0 : ZMod 1009) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 1009).mpr (Nat.dvd_of_mod_eq_zero hzs)
        simp only [ite_true, h0, zero_mul, zero_add]
      · rw [nat_beq_false hzs]
        simp only [Bool.false_eq_true, ite_false, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
        rw [hfoldU (List.range 11) 0 s hs14]
        simp only [Nat.cast_zero, zero_add]
        ring
  unfold dotGroupZ
  rw [hfoldS (List.range 14) 0 (fun s hs => List.mem_range.mp hs), Nat.cast_zero, zero_add]
  have hfin14 : List.range 14 = (List.finRange 14).map Fin.val := by simp
  have hfin11 : List.range 11 = (List.finRange 11).map Fin.val := by simp
  rw [hfin14, List.map_map, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl; intro s _
  dsimp only [Function.comp_apply]
  rw [hfin11, List.map_map, ← Fin.sum_univ_def, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ui _
  dsimp only [Function.comp_apply]
  rw [hc ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩]
  ring

/-- Helper: if `zList` satisfies `dotGroupZ` for a `BRowSpec`'s `bScaledZMod` vector,
then the corresponding row of `U_mod *ᵥ zList` vanishes. -/
theorem row_zero_of_dotGroupZ {N : ℕ} (cols : Fin N → Col 13)
    (hpar : ∀ j : Fin N, (cols j).u % 2 = 0 ∧ (cols j).v % 2 = 0 ∧ (cols j).v ≤ 8)
    (hub : ∀ j : Fin N, (cols j).u ≤ 20)
    (bs : BRowSpec) (ht : bs.t < 5)
    (hden : bs.x ≠ 0 →
      (needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den % 1009 ≠ 0)
    (cList : List ℕ) (x : Fin N → ZMod 1009)
    (hc : ∀ idx : Fin 770, bernLift cols x idx = (cList.getD idx.val 0 : ZMod 1009))
    (hdot : dotGroupZ bs.i bs.r bs.t ((List.range 14).map (bScaledZMod bs)) cList % 1009 = 0) :
    (∑ j : Fin N, (bspecEntry bs (cols j) : ZMod 1009) * x j) = 0 := by
  have hsum : (∑ j : Fin N, (bspecEntry bs (cols j) : ZMod 1009) * x j) =
      (bRowScaleMod bs : ZMod 1009) *
        ∑ s : Fin 14, ∑ ui : Fin 11,
          (tayMod5 (2 * ui.val) bs.i bs.r : ZMod 1009) *
          (bScaledZMod bs s.val : ZMod 1009) *
          bernLift cols x ⟨liftIdx bs.t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩ := by
    rw [sum_bernLift_eq cols hpar hub bs.i bs.r bs.t ht (fun s => (bScaledZMod bs s : ZMod 1009)) x,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [bspecEntry_mod_eq_factor bs (cols j) (hpar j).2.1 (by have := hub j; omega) hden]
    ring
  rw [hsum]
  have hd := dotGroupZ_sound bs.i bs.r bs.t ht ((List.range 14).map (bScaledZMod bs)) cList
    (bernLift cols x) (fun idx => (hc idx).symm)
  have hcast : ((dotGroupZ bs.i bs.r bs.t ((List.range 14).map (bScaledZMod bs)) cList : ℕ) : ZMod 1009) = 0 := by
    rw [← ZMod.natCast_mod, hdot, Nat.cast_zero]
  rw [hd] at hcast
  have hget : ∀ s : Fin 14,
      ((List.range 14).map (bScaledZMod bs)).getD s.val 0 = bScaledZMod bs s.val := by
    intro s
    rw [List.getD_eq_getElem _ _ (by simp [s.isLt]), List.getElem_map, List.getElem_range]
  simp_rw [hget] at hcast
  rw [hcast, mul_zero]

/-- Kernel-check a `BRowSpec` list against a precomputed `cList = computeBernLiftList`. -/
def checkKernelBSpec (specs : List BRowSpec) (cList : List ℕ) : Bool :=
  specs.all fun bs =>
    Nat.beq (dotGroupZ bs.i bs.r bs.t ((List.range 14).map (bScaledZMod bs)) cList % 1009) 0

/-- Given a `BRowSpec` list, if `U_mod *ᵥ x = 0`, then any `zrow` obtained by a checked
`(ZMod 1009)`-linear combination of the group's `bScaledZMod` rows annihilates `bernLift cols x`. -/
theorem deRow_zero_of_group_comb {N R : ℕ}
    (cols : Fin N → Col 13)
    (hpar : ∀ j : Fin N, (cols j).u % 2 = 0 ∧ (cols j).v % 2 = 0 ∧ (cols j).v ≤ 8)
    (hub : ∀ j : Fin N, (cols j).u ≤ 20)
    (U_mat : Matrix (Fin R) (Fin N) ℤ)
    (specs : List BRowSpec)
    (hU : ∀ (r : Fin R) (j : Fin N),
      U_mat r j = bspecEntry (specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩) (cols j))
    (hbt : ∀ r : Fin R, (specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩).t < 5)
    (hden : ∀ r : Fin R,
      let bs := specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩
      bs.x ≠ 0 → (needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den % 1009 ≠ 0)
    (x : Fin N → ZMod 1009) (hx : reduceMat 1009 U_mat *ᵥ x = 0)
    (i r_u t : ℕ) (ht : t < 5)
    (zrow : List ℕ)
    (comb : List (ℕ × ℕ))
    (hcomb_ok : comb.all (fun p =>
      let bs := specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩
      decide (p.1 < R) && Nat.beq bs.i i && Nat.beq bs.r r_u && Nat.beq bs.t t) = true)
    (hcomb_eq : (List.range 14).all (fun s =>
      Nat.beq ((comb.map fun p => p.2 * bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s).sum % 1009)
        (zrow.getD s 0 % 1009)) = true) :
    (∑ s : Fin 14, ∑ ui : Fin 11,
      (tayMod5 (2 * ui.val) i r_u : ZMod 1009) * (zrow.getD s.val 0 : ZMod 1009) *
        bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) = 0 := by
  have hrow_zero (r : Fin R) :
      let bs := specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩
      (∑ s : Fin 14, ∑ ui : Fin 11,
        (tayMod5 (2 * ui.val) bs.i bs.r : ZMod 1009) * (bScaledZMod bs s.val : ZMod 1009) *
          bernLift cols x ⟨liftIdx bs.t s.val ui.val, liftIdx_lt (hbt r) s.isLt ui.isLt⟩) = 0 := by
    let bs := specs.getD r.val ⟨0, 0, 0, 0, 0, 0, 0⟩
    have hr := congrFun hx r
    change (∑ j : Fin N, (U_mat r j : ZMod 1009) * x j) = 0 at hr
    simp_rw [hU r] at hr
    have hfactor : (∑ j : Fin N, (bspecEntry bs (cols j) : ZMod 1009) * x j) =
        (bRowScaleMod bs : ZMod 1009) *
          ∑ s : Fin 14, ∑ ui : Fin 11,
            (tayMod5 (2 * ui.val) bs.i bs.r : ZMod 1009) * (bScaledZMod bs s.val : ZMod 1009) *
              bernLift cols x ⟨liftIdx bs.t s.val ui.val, liftIdx_lt (hbt r) s.isLt ui.isLt⟩ := by
      rw [sum_bernLift_eq cols hpar hub bs.i bs.r bs.t (hbt r) (fun s => (bScaledZMod bs s : ZMod 1009)) x,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [bspecEntry_mod_eq_factor bs (cols j) (hpar j).2.1 (by have := hub j; omega) (hden r)]
      ring
    rw [hfactor] at hr
    exact (mul_eq_zero.mp hr).resolve_left (bRowScaleMod_ne_zero bs (hden r))
  have hz_eq (s : Fin 14) :
      (zrow.getD s.val 0 : ZMod 1009) =
        (comb.map fun p => (p.2 : ZMod 1009) *
          (bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009)).sum := by
    have hs := List.all_eq_true.mp hcomb_eq s.val (List.mem_range.mpr s.isLt)
    have heq := Nat.beq_eq.mp hs
    have hcast := congrArg (fun m : ℕ => (m : ZMod 1009)) heq
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_list_sum, List.map_map] at hcast
    convert hcast.symm using 2
    ext p
    simp [Nat.cast_mul]
  simp_rw [hz_eq]
  have hdist : ∀ (cs : List (ℕ × ℕ)),
      (∑ s : Fin 14, ∑ ui : Fin 11,
        (tayMod5 (2 * ui.val) i r_u : ZMod 1009) *
        (cs.map fun p => (p.2 : ZMod 1009) *
          (bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009)).sum *
        bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) =
      (cs.map fun p => (p.2 : ZMod 1009) *
        ∑ s : Fin 14, ∑ ui : Fin 11,
          (tayMod5 (2 * ui.val) i r_u : ZMod 1009) *
          (bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009) *
          bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit : (∑ s : Fin 14, ∑ ui : Fin 11,
          (tayMod5 (2 * ui.val) i r_u : ZMod 1009) *
          ((p.2 : ZMod 1009) * (bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009) +
            (ps.map fun q => (q.2 : ZMod 1009) *
              (bScaledZMod (specs.getD q.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009)).sum) *
          bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) =
        (p.2 : ZMod 1009) *
          (∑ s : Fin 14, ∑ ui : Fin 11,
            (tayMod5 (2 * ui.val) i r_u : ZMod 1009) *
            (bScaledZMod (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009) *
            bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) +
        (∑ s : Fin 14, ∑ ui : Fin 11,
          (tayMod5 (2 * ui.val) i r_u : ZMod 1009) *
          (ps.map fun q => (q.2 : ZMod 1009) *
            (bScaledZMod (specs.getD q.1 ⟨0, 0, 0, 0, 0, 0, 0⟩) s.val : ZMod 1009)).sum *
          bernLift cols x ⟨liftIdx t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ui _
        ring
      rw [hsplit, ih]
  rw [hdist comb]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have hok := List.all_eq_true.mp hcomb_ok p hp
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  have hpR : p.1 < R := of_decide_eq_true hok.1.1.1
  have hi_eq : (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩).i = i := hok.1.1.2
  have hr_eq : (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩).r = r_u := hok.1.2
  have ht_eq : (specs.getD p.1 ⟨0, 0, 0, 0, 0, 0, 0⟩).t = t := hok.2
  have hz := hrow_zero ⟨p.1, hpR⟩
  dsimp only at hz
  simp only [hi_eq, hr_eq, ht_eq] at hz
  rw [hz, mul_zero]

/-! ### 4. Fast `O(1)` Bernstein cover checker (zero `ℚ` arithmetic in `needs` loop) -/

def checkBernSupportFast : Bool :=
  (List.range 13).all fun dd =>
  (List.range 5).all fun t =>
    (if bernCoeff 1 dd t != 0 then decide (2 * t ≤ dd) else true) &&
    (if bernCoeff 0 dd t != 0 then decide (4 - t ≤ dd) else true) &&
    (if bernCoeff 2 dd t != 0 then decide (4 - t ≤ dd) else true)

theorem checkBernSupportFast_true : checkBernSupportFast = true := by decide +kernel

private theorem bernCoeff_v0_le (j dd t : ℕ) (hj : j < 3) (hd : dd < 13) (ht : t < 5)
    (hnz : bernCoeff j dd t ≠ 0) :
    (if (if j = 0 then 2 else j) = 1 then 2 * t else 4 - t) ≤ dd := by
  have h1 := List.all_eq_true.mp checkBernSupportFast_true dd (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h2
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjc with rfl | rfl | rfl
  · have hb : (bernCoeff 0 dd t != 0) = true := bne_iff_ne.mpr hnz
    have h := h2.1.2; rw [hb] at h; exact of_decide_eq_true (by simpa using h)
  · have hb : (bernCoeff 1 dd t != 0) = true := bne_iff_ne.mpr hnz
    have h := h2.1.1; rw [hb] at h; exact of_decide_eq_true (by simpa using h)
  · have hb : (bernCoeff 2 dd t != 0) = true := bne_iff_ne.mpr hnz
    have h := h2.2; rw [hb] at h; exact of_decide_eq_true (by simpa using h)

/-- Check coverage using the `468` group constraints directly (zero `ℚ` arithmetic). -/
def checkBSpecGroupCover (specs : List BRowSpec) : Bool :=
  let pairs : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(2,1)]
  [2, 3, 4].all fun i_rep =>
  (List.range 7).all fun r =>
    if i_rep == 2 && r % 2 == 1 then true
    else
      (List.range 5).all fun t =>
        let collapsed := (List.range 14).all fun h' =>
          specs.contains ⟨i_rep, r, t, h', 0, 0, 0⟩
        if collapsed then true
        else
          [1, 2].all fun j_rep =>
            let v0 := if j_rep == 1 then 2 * t else 4 - t
            pairs.all fun p =>
              let m := 13 - (4 + r) * p.1 - (2 + v0) * p.2
              (List.range m).all fun h =>
                specs.contains ⟨i_rep, r, t, h, p.1, p.2, j_rep⟩

/-- Explicit list of the `468` group constraints in canonical order (`O(468)` check). -/
def expectedBSpecs : List BRowSpec :=
  let pairs : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(2,1)]
  [2, 3, 4].flatMap fun i_rep =>
  (List.range 7).flatMap fun r =>
    if i_rep == 2 && r % 2 == 1 then []
    else
      (List.range 5).flatMap fun t =>
        let jets := [1, 2].flatMap fun j_rep =>
          let v0 := if j_rep == 1 then 2 * t else 4 - t
          pairs.flatMap fun p =>
            let m := 13 - (4 + r) * p.1 - (2 + v0) * p.2
            (List.range m).map fun h => ⟨i_rep, r, t, h, p.1, p.2, j_rep⟩
        if 13 < jets.length then
          (List.range 14).map fun h' => ⟨i_rep, r, t, h', 0, 0, 0⟩
        else jets

def bspecEq (a b : BRowSpec) : Bool :=
  Nat.beq a.i b.i && Nat.beq a.r b.r && Nat.beq a.t b.t &&
  Nat.beq a.h b.h && Nat.beq a.x b.x && Nat.beq a.y b.y && Nat.beq a.j0 b.j0

theorem bspecEq_sound {a b : BRowSpec} (h : bspecEq a b = true) : a = b := by
  cases a; cases b
  unfold bspecEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hi, hr⟩, ht⟩, hh⟩, hx⟩, hy⟩, hj⟩
  congr

def checkBSpecListEq : List BRowSpec → List BRowSpec → Bool
  | [], [] => true
  | a :: as, b :: bs => bspecEq a b && checkBSpecListEq as bs
  | _, _ => false

theorem checkBSpecListEq_sound : ∀ {as bs : List BRowSpec}, checkBSpecListEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold checkBSpecListEq at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rw [bspecEq_sound h1, checkBSpecListEq_sound h2]
  | [], _ :: _, h => by simp [checkBSpecListEq] at h
  | _ :: _, [], h => by simp [checkBSpecListEq] at h

theorem checkBSpecGroupCover_of_expected (specs : List BRowSpec)
    (heq : checkBSpecListEq expectedBSpecs specs = true) :
    checkBSpecGroupCover specs = true := by
  have hs : expectedBSpecs = specs := checkBSpecListEq_sound heq
  subst hs
  unfold checkBSpecGroupCover
  have hmem_of : ∀ (i_rep r t : ℕ) (hi : i_rep ∈ ([2, 3, 4] : List ℕ)) (hr : r < 7)
      (hskip : ¬(i_rep = 2 ∧ r % 2 = 1)) (ht : t < 5),
      let pairs : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(2,1)]
      let jets := [1, 2].flatMap fun j_rep =>
        let v0 := if j_rep == 1 then 2 * t else 4 - t
        pairs.flatMap fun p =>
          let m := 13 - (4 + r) * p.1 - (2 + v0) * p.2
          (List.range m).map fun h => (⟨i_rep, r, t, h, p.1, p.2, j_rep⟩ : BRowSpec)
      (if 13 < jets.length then (List.range 14).map fun h' => (⟨i_rep, r, t, h', 0, 0, 0⟩ : BRowSpec)
       else jets) ⊆ expectedBSpecs := by
    intro i_rep r t hi hr hskip ht pairs jets x hx
    unfold expectedBSpecs
    refine List.mem_flatMap.mpr ⟨i_rep, hi, ?_⟩
    refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
    have hsf : (i_rep == 2 && r % 2 == 1) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h1 : i_rep = 2
      · right; exact beq_false_of_ne (fun h2 => hskip ⟨h1, h2⟩)
      · left; exact beq_false_of_ne h1
    rw [hsf]; simp only [Bool.false_eq_true, ite_false]
    exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hx⟩
  apply List.all_eq_true.mpr; intro i_rep hi
  apply List.all_eq_true.mpr; intro r hr
  have hr7 : r < 7 := List.mem_range.mp hr
  by_cases hskip : i_rep = 2 ∧ r % 2 = 1
  · simp [hskip.1, hskip.2]
  · have hsf : (i_rep == 2 && r % 2 == 1) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h1 : i_rep = 2
      · right; exact beq_false_of_ne (fun h2 => hskip ⟨h1, h2⟩)
      · left; exact beq_false_of_ne h1
    rw [hsf]; simp only [Bool.false_eq_true, ite_false]
    apply List.all_eq_true.mpr; intro t ht
    have ht5 : t < 5 := List.mem_range.mp ht
    have hsub := hmem_of i_rep r t hi hr7 hskip ht5
    dsimp only at hsub
    set jets := ([1, 2] : List ℕ).flatMap fun j_rep =>
      let v0 := if j_rep == 1 then 2 * t else 4 - t
      ([(1,1),(1,2),(1,3),(1,4),(2,1)] : List (ℕ × ℕ)).flatMap fun p =>
        let m := 13 - (4 + r) * p.1 - (2 + v0) * p.2
        (List.range m).map fun h => (⟨i_rep, r, t, h, p.1, p.2, j_rep⟩ : BRowSpec)
    by_cases hbig : 13 < jets.length
    · rw [ite_eq_left hbig] at hsub
      have hcol : ((List.range 14).all fun h' => expectedBSpecs.contains ⟨i_rep, r, t, h', 0, 0, 0⟩) = true := by
        apply List.all_eq_true.mpr; intro h' hh'
        exact List.contains_iff_mem.mpr (hsub (List.mem_map.mpr ⟨h', hh', rfl⟩))
      rw [hcol]; simp
    · rw [ite_eq_right hbig] at hsub
      split_ifs
      · rfl
      · apply List.all_eq_true.mpr; intro j_rep hj
        apply List.all_eq_true.mpr; intro p hp
        apply List.all_eq_true.mpr; intro h hh
        apply List.contains_iff_mem.mpr
        apply hsub
        exact List.mem_flatMap.mpr ⟨j_rep, hj,
          List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨h, hh, rfl⟩⟩⟩

private theorem coprime_pair_53 (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hxy : 4 * x + 2 * y < 13) :
    (x, y) ∈ ([(1,1),(1,2),(1,3),(1,4),(2,1)] : List (ℕ × ℕ)) := by
  have hx2 : x ≤ 2 := by omega
  have hy4 : y ≤ 4 := by omega
  have : x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl
  · have : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · have : y = 1 ∨ y = 2 := by omega
    rcases this with rfl | rfl
    · decide
    · exfalso; norm_num [Nat.Coprime] at hc

theorem checkBSpecCover_of_groupCover (specs : List BRowSpec)
    (hg : checkBSpecGroupCover specs = true) :
    checkBSpecCover specs = true := by
  unfold checkBSpecCover
  apply List.all_eq_true.mpr
  intro a ha
  unfold needs at ha
  obtain ⟨x, hxR, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨y, hyR, ha⟩ := List.mem_flatMap.mp ha
  by_cases hcond : 0 < x ∧ 0 < y ∧ x.Coprime y
  · rw [ite_eq_left hcond] at ha
    obtain ⟨r, hrR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, hdR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t', ht'R, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hiR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, hjR, ha⟩ := List.mem_map.mp ha
    subst ha
    simp only [List.mem_range] at hxR hyR hrR hdR ht'R hiR hjR
    dsimp only
    let i_rep := if i < 2 then 4 - i else i
    let j_rep := if j = 0 then 2 else j
    by_cases hzero : i_rep = 2 ∧ r % 2 = 1
    · rw [ite_eq_left hzero]
    · rw [ite_eq_right hzero]
      apply List.all_eq_true.mpr
      intro t htR
      have ht5 : t < 5 := List.mem_range.mp htR
      by_cases hbz : bernCoeff j d t = 0
      · simp [hbz]
      · have hbne : (bernCoeff j d t == 0) = false := by simp [hbz]
        rw [hbne]; simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true]
        have hxy_lt : 4 * x + 2 * y < 13 := by
          have : 0 < 13 - 4 * x - 2 * y := by omega
          omega
        have hmem_pair := coprime_pair_53 x y hcond.1 hcond.2.1 hcond.2.2 hxy_lt
        have hi_mem : i_rep ∈ ([2, 3, 4] : List ℕ) := by
          change (if i < 2 then 4 - i else i) ∈ ([2, 3, 4] : List ℕ)
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        have hj_mem : j_rep ∈ ([1, 2] : List ℕ) := by
          change (if j = 0 then 2 else j) ∈ _
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        have hr7 : r < 7 := by omega
        have hd13 : d < 13 := Nat.lt_of_lt_of_le hdR (Nat.sub_le_of_le_add (by omega))
        have hv0_le : (if j_rep = 1 then 2 * t else 4 - t) ≤ d :=
          bernCoeff_v0_le j d t hjR hd13 ht5 hbz
        have ht'_lt : t' < 13 - (4 + r) * x - (2 + (if j_rep = 1 then 2 * t else 4 - t)) * y := by
          have hmul : (2 + (if j_rep = 1 then 2 * t else 4 - t)) * y ≤ (2 + d) * y :=
            Nat.mul_le_mul_right y (by omega)
          omega
        unfold checkBSpecGroupCover at hg
        have hg1 := List.all_eq_true.mp hg i_rep hi_mem
        have hg2 := List.all_eq_true.mp hg1 r (List.mem_range.mpr hr7)
        have hnotz : (i_rep == 2 && r % 2 == 1) = false := by
          by_cases h1 : i_rep = 2
          · have h2 : r % 2 ≠ 1 := fun h => hzero ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        rw [hnotz] at hg2; simp only [Bool.false_eq_true, ite_false] at hg2
        have hg3 := List.all_eq_true.mp hg2 t htR
        by_cases hcol : ((List.range 14).all fun h' => specs.contains ⟨i_rep, r, t, h', 0, 0, 0⟩) = true
        · exact Or.inl hcol
        · have hcolf : ((List.range 14).all fun h' => specs.contains ⟨i_rep, r, t, h', 0, 0, 0⟩) = false :=
            Bool.eq_false_iff.mpr hcol
          rw [hcolf] at hg3; simp only [Bool.false_eq_true, ite_false] at hg3
          have hg4 := List.all_eq_true.mp hg3 j_rep hj_mem
          have hg5 := List.all_eq_true.mp hg4 (x, y) hmem_pair
          have hg6 := List.all_eq_true.mp hg5 t' (List.mem_range.mpr (by
            by_cases hj1 : j_rep = 1 <;> simp [hj1] at ht'_lt ⊢ <;> exact ht'_lt))
          exact Or.inr hg6
  · rw [ite_eq_right hcond] at ha; cases ha

/-! ### 5. Balanced binary tree `BTree` for `O(log N)` random access inside `decide +kernel` -/

/-- Fixed-depth complete binary tree (size `2 ^ d`) for `O(d)` kernel lookup. -/
inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get {α : Type*} : ℕ → BTree α → ℕ → α → α
  | 0, .leaf v, _, _ => v
  | d + 1, .node l r, i, def_ =>
    let half := 2 ^ d
    if i < half then BTree.get d l i def_ else BTree.get d r (i - half) def_
  | _, _, _, def_ => def_

def BTree.toList {α : Type*} : BTree α → List α
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

def BTree.ofListAux {α : Type*} (def_ : α) : ℕ → List α → BTree α
  | 0, [] => .leaf def_
  | 0, x :: _ => .leaf x
  | d + 1, xs =>
    let half := 2 ^ d
    .node (BTree.ofListAux def_ d (xs.take half)) (BTree.ofListAux def_ d (xs.drop half))

theorem BTree.ofListAux_get {α : Type*} (def_ : α) (d : ℕ) (xs : List α) (i : ℕ) (hi : i < 2 ^ d) :
    BTree.get d (BTree.ofListAux def_ d xs) i def_ = xs.getD i def_ := by
  induction d generalizing xs i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    cases xs <;> simp [BTree.ofListAux, BTree.get]
  | succ d ih =>
    simp only [BTree.ofListAux, BTree.get]
    by_cases hlt : i < 2 ^ d
    · rw [ite_eq_left hlt, ih (xs.take (2 ^ d)) i hlt]
      by_cases hxl : i < xs.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
          List.getElem_take, ← List.getD_eq_getElem _ _ hxl]
      · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
          List.getD_eq_default _ _ (by omega)]
    · rw [ite_eq_right hlt, ih (xs.drop (2 ^ d)) (i - 2 ^ d) (by rw [pow_succ] at hi; omega)]
      by_cases hxl : i < xs.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; omega),
          List.getElem_drop, List.getD_eq_getElem _ _ hxl]
        congr 1; omega
      · rw [List.getD_eq_default _ _ (by rw [List.length_drop]; omega),
          List.getD_eq_default _ _ (by omega)]

/-- `BTree.isDepth d t = true` iff `t` is a complete binary tree of depth `d`. -/
def BTree.isDepth {α : Type*} : ℕ → BTree α → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => l.isDepth d && r.isDepth d
  | _, _ => false

theorem BTree.toList_length {α : Type*} (d : ℕ) (t : BTree α) (h : t.isDepth d = true) :
    t.toList.length = 2 ^ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => simp [BTree.toList]
    | node _ _ => simp [BTree.isDepth] at h
  | succ d ih =>
    cases t with
    | leaf _ => simp [BTree.isDepth] at h
    | node l r =>
      simp only [BTree.isDepth, Bool.and_eq_true] at h
      simp only [BTree.toList, List.length_append, ih l h.1, ih r h.2, pow_succ]
      omega

theorem BTree.get_eq_toList_getD {α : Type*} (d : ℕ) (t : BTree α) (h : t.isDepth d = true)
    (i : ℕ) (hi : i < 2 ^ d) (def_ : α) :
    BTree.get d t i def_ = t.toList.getD i def_ := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      subst hi0; simp [BTree.get, BTree.toList]
    | node _ _ => simp [BTree.isDepth] at h
  | succ d ih =>
    cases t with
    | leaf _ => simp [BTree.isDepth] at h
    | node l r =>
      simp only [BTree.isDepth, Bool.and_eq_true] at h
      have hll : l.toList.length = 2 ^ d := BTree.toList_length d l h.1
      have hrl : r.toList.length = 2 ^ d := BTree.toList_length d r h.2
      simp only [BTree.get, BTree.toList]
      by_cases hlt : i < 2 ^ d
      · rw [ite_eq_left hlt, ih l h.1 i hlt]
        rw [List.getD_eq_getElem l.toList def_ (by rw [hll]; exact hlt),
          List.getD_eq_getElem (l.toList ++ r.toList) def_ (by rw [List.length_append, hll, hrl]; omega),
          List.getElem_append_left (by rw [hll]; exact hlt)]
      · rw [ite_eq_right hlt, ih r h.2 (i - 2 ^ d) (by rw [pow_succ] at hi; omega)]
        rw [List.getD_eq_getElem r.toList def_ (by rw [hrl]; rw [pow_succ] at hi; omega),
          List.getD_eq_getElem (l.toList ++ r.toList) def_ (by rw [List.length_append, hll, hrl]; rw [pow_succ] at hi; omega),
          List.getElem_append_right (by rw [hll]; omega)]
        congr 1; omega

theorem BTree.get_eq_take_getD {α : Type*} (d : ℕ) (t : BTree α) (h : t.isDepth d = true)
    (n i : ℕ) (hin : i < n) (hi : i < 2 ^ d) (def_ : α) :
    BTree.get d t i def_ = (t.toList.take n).getD i def_ := by
  rw [BTree.get_eq_toList_getD d t h i hi def_]
  have hlen : t.toList.length = 2 ^ d := BTree.toList_length d t h
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi),
    List.getD_eq_getElem _ _ (by rw [List.length_take, hlen]; omega),
    List.getElem_take]

/-- Fast `O(m log m)` permutation inverse check using depth-`10` `BTree` (`m ≤ 1024`). -/
def checkPermInvFast (m : ℕ) (p pinv : List ℕ) : Bool :=
  let tp := BTree.ofListAux m 10 p
  let ti := BTree.ofListAux m 10 pinv
  Nat.beq p.length m &&
  Nat.beq pinv.length m &&
  (List.range m).all fun i =>
    let pi := BTree.get 10 tp i m
    let qi := BTree.get 10 ti i m
    decide (pi < m) && Nat.beq (BTree.get 10 ti pi m) i &&
    decide (qi < m) && Nat.beq (BTree.get 10 tp qi m) i

theorem checkPermInv_of_fast (m : ℕ) (hm : m ≤ 1024) (p pinv : List ℕ)
    (h : checkPermInvFast m p pinv = true) : checkPermInv m p pinv = true := by
  unfold checkPermInvFast at h
  unfold checkPermInv
  simp only [Bool.and_eq_true, Nat.beq_eq] at h ⊢
  refine ⟨⟨h.1.1, h.1.2⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have him : i < m := List.mem_range.mp hi
  have hf := List.all_eq_true.mp h.2 i hi
  simp only [Bool.and_eq_true, Nat.beq_eq] at hf ⊢
  rw [BTree.ofListAux_get m 10 p i (by omega)] at hf
  rw [BTree.ofListAux_get m 10 pinv i (by omega)] at hf
  have hpi : p.getD i m < m := of_decide_eq_true hf.1.1.1
  have hqi : pinv.getD i m < m := of_decide_eq_true hf.1.2
  rw [BTree.ofListAux_get m 10 pinv (p.getD i m) (by omega)] at hf
  rw [BTree.ofListAux_get m 10 p (pinv.getD i m) (by omega)] at hf
  exact ⟨⟨hf.1.1.1, hf.1.1.2⟩, ⟨hf.1.2, hf.2⟩⟩

/-- Fast `O(log N)` version of `checkLURowMerge` using prebuilt depth-`10` `BTree`s. -/
def checkLURowMergeTree (lRow : List (ℕ × ℕ)) (uTree : BTree (List (ℕ × ℕ)))
    (cpermInvTree : BTree ℕ) (origMRow : List (ℕ × ℕ)) : Bool :=
  let lhs := mergeFold 9 (lRow.map fun p => scaleSparse p.2 (BTree.get 10 uTree p.1 []))
  let rhs := mergeFold 8 (origMRow.map fun p => [(BTree.get 10 cpermInvTree p.1 770, p.2 % 1009)])
  lhs == rhs

theorem checkLURowMerge_of_tree (lRow : List (ℕ × ℕ)) (uRows : List (List (ℕ × ℕ)))
    (cpermInv : List ℕ) (origMRow : List (ℕ × ℕ))
    (hlb : ∀ p ∈ lRow, p.1 < 1024) (hmb : ∀ p ∈ origMRow, p.1 < 1024)
    (h : checkLURowMergeTree lRow (BTree.ofListAux [] 10 uRows)
      (BTree.ofListAux 770 10 cpermInv) origMRow = true) :
    checkLURowMerge lRow uRows cpermInv origMRow = true := by
  unfold checkLURowMergeTree at h
  unfold checkLURowMerge
  have hl : (lRow.map fun p => scaleSparse p.2 (BTree.get 10 (BTree.ofListAux [] 10 uRows) p.1 [])) =
      (lRow.map fun p => scaleSparse p.2 (uRows.getD p.1 [])) := by
    apply List.map_congr_left; intro p hp
    rw [BTree.ofListAux_get [] 10 uRows p.1 (hlb p hp)]
  have hr : (origMRow.map fun p => [(BTree.get 10 (BTree.ofListAux 770 10 cpermInv) p.1 770, p.2 % 1009)]) =
      (origMRow.map fun p => [(cpermInv.getD p.1 770, p.2 % 1009)]) := by
    apply List.map_congr_left; intro p hp
    rw [BTree.ofListAux_get 770 10 cpermInv p.1 (hmb p hp)]
  rw [hl, hr] at h
  exact h

/-- Direct zero-overhead equivalence when `uRows = uTree.toList.take 770` and
`cpermInv = cpermInvTree.toList.take 770`. -/
theorem checkLURowMerge_of_take (lRow : List (ℕ × ℕ)) (uTree : BTree (List (ℕ × ℕ)))
    (cpermInvTree : BTree ℕ) (origMRow : List (ℕ × ℕ))
    (huD : uTree.isDepth 10 = true) (hcD : cpermInvTree.isDepth 10 = true)
    (hlb : ∀ p ∈ lRow, p.1 < 770) (hmb : ∀ p ∈ origMRow, p.1 < 770)
    (h : checkLURowMergeTree lRow uTree cpermInvTree origMRow = true) :
    checkLURowMerge lRow (uTree.toList.take 770) (cpermInvTree.toList.take 770) origMRow = true := by
  unfold checkLURowMergeTree at h
  unfold checkLURowMerge
  have hl : (lRow.map fun p => scaleSparse p.2 (BTree.get 10 uTree p.1 [])) =
      (lRow.map fun p => scaleSparse p.2 ((uTree.toList.take 770).getD p.1 [])) := by
    apply List.map_congr_left; intro p hp
    have hp770 := hlb p hp
    rw [BTree.get_eq_take_getD 10 uTree huD 770 p.1 hp770 (by omega) []]
  have hr : (origMRow.map fun p => [(BTree.get 10 cpermInvTree p.1 770, p.2 % 1009)]) =
      (origMRow.map fun p => [((cpermInvTree.toList.take 770).getD p.1 770, p.2 % 1009)]) := by
    apply List.map_congr_left; intro p hp
    have hp770 := hmb p hp
    rw [BTree.get_eq_take_getD 10 cpermInvTree hcD 770 p.1 hp770 (by omega) 770]
  rw [hl, hr] at h
  exact h

/-- `O(log N)` version of `dotGroupZ` reading from a depth-`10` `BTree ℕ`. -/
def dotGroupZTree (i r_u t : ℕ) (zrow : List ℕ) (cTree : BTree ℕ) : ℕ :=
  (List.range 14).foldl (fun accS s =>
    let zs := zrow.getD s 0 % 1009
    if Nat.beq zs 0 then accS
    else
      let inner := (List.range 11).foldl (fun accU ui =>
        let tv := tayMod5 (2 * ui) i r_u
        if Nat.beq tv 0 then accU
        else (accU + tv * BTree.get 10 cTree (liftIdx t s ui) 0) % 1009) 0
      (accS + zs * inner) % 1009) 0

def checkKernelBSpecTree (specs : List BRowSpec) (cTree : BTree ℕ) : Bool :=
  specs.all fun bs =>
    Nat.beq (dotGroupZTree bs.i bs.r bs.t ((List.range 14).map (bScaledZMod bs)) cTree % 1009) 0

theorem dotGroupZTree_eq (i r_u t : ℕ) (ht : t < 5) (zrow : List ℕ) (cTree : BTree ℕ)
    (hcD : cTree.isDepth 10 = true) :
    dotGroupZTree i r_u t zrow cTree = dotGroupZ i r_u t zrow (cTree.toList.take 770) := by
  have hfold_congr : ∀ (xs : List ℕ) (f g : ℕ → ℕ → ℕ) (init : ℕ),
      (∀ b a, a ∈ xs → f b a = g b a) → xs.foldl f init = xs.foldl g init := by
    intro xs f g init h
    induction xs generalizing init with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, h init x (by simp)]
      exact ih _ (fun b a ha => h b a (by simp [ha]))
  unfold dotGroupZTree dotGroupZ
  apply hfold_congr
  intro accS s hs
  have hs14 : s < 14 := List.mem_range.mp hs
  dsimp only
  split_ifs
  · rfl
  · have hinner := hfold_congr (List.range 11)
      (fun accU ui =>
        let tv := tayMod5 (2 * ui) i r_u
        if Nat.beq tv 0 then accU
        else (accU + tv * BTree.get 10 cTree (liftIdx t s ui) 0) % 1009)
      (fun accU ui =>
        let tv := tayMod5 (2 * ui) i r_u
        if Nat.beq tv 0 then accU
        else (accU + tv * (cTree.toList.take 770).getD (liftIdx t s ui) 0) % 1009)
      0 (fun accU ui hui => by
        have hui11 : ui < 11 := List.mem_range.mp hui
        have hidx : liftIdx t s ui < 770 := liftIdx_lt ht hs14 hui11
        dsimp only
        rw [BTree.get_eq_take_getD 10 cTree hcD 770 (liftIdx t s ui) hidx (by omega) 0])
    rw [hinner]

theorem checkKernelBSpec_of_tree (specs : List BRowSpec) (cTree : BTree ℕ)
    (hcD : cTree.isDepth 10 = true) (ht : ∀ bs ∈ specs, bs.t < 5)
    (h : checkKernelBSpecTree specs cTree = true) :
    checkKernelBSpec specs (cTree.toList.take 770) = true := by
  unfold checkKernelBSpecTree at h
  unfold checkKernelBSpec
  apply List.all_eq_true.mpr
  intro bs hbs
  rw [← dotGroupZTree_eq bs.i bs.r bs.t (ht bs hbs) _ cTree hcD]
  exact List.all_eq_true.mp h bs hbs

/-! ### 6. Zero-`ℚ` lookup table for `needCentre 5 3` mod `1009` -/

def needCentreMod53 (i j0 x y : ℕ) : ℕ :=
  match i, j0, x, y with
  | 2, 1, 1, 1 => 993 | 2, 1, 1, 2 => 977 | 2, 1, 1, 3 => 961 | 2, 1, 1, 4 => 945 | 2, 1, 2, 1 => 1001
  | 2, 2, 1, 1 => 8   | 2, 2, 1, 2 => 16  | 2, 2, 1, 3 => 24  | 2, 2, 1, 4 => 32  | 2, 2, 2, 1 => 4
  | 3, 1, 1, 1 => 24  | 3, 1, 1, 2 => 48  | 3, 1, 1, 3 => 72  | 3, 1, 1, 4 => 96  | 3, 1, 2, 1 => 12
  | 3, 2, 1, 1 => 997 | 3, 2, 1, 2 => 985 | 3, 2, 1, 3 => 973 | 3, 2, 1, 4 => 961 | 3, 2, 2, 1 => 1003
  | 4, 1, 1, 1 => 913 | 4, 1, 1, 2 => 817 | 4, 1, 1, 3 => 721 | 4, 1, 1, 4 => 625 | 4, 1, 2, 1 => 961
  | 4, 2, 1, 1 => 48  | 4, 2, 1, 2 => 96  | 4, 2, 1, 3 => 144 | 4, 2, 1, 4 => 192 | 4, 2, 2, 1 => 24
  | _, _, _, _ => 0

def validBSpecDomain (bs : BRowSpec) : Bool :=
  bs.t < 5 &&
  (bs.x == 0 ||
    ((bs.i == 2 || bs.i == 3 || bs.i == 4) &&
     (bs.j0 == 1 || bs.j0 == 2) &&
     ((bs.x == 1 && (bs.y == 1 || bs.y == 2 || bs.y == 3 || bs.y == 4)) ||
      (bs.x == 2 && bs.y == 1))))

private def checkNeedCentreTable53 : Bool :=
  [2, 3, 4].all fun i =>
  [1, 2].all fun j0 =>
  [(1,1),(1,2),(1,3),(1,4),(2,1)].all fun p =>
    let q := needCentre 5 3 ⟨i, j0, p.1, p.2, 0, 0, 0⟩
    decide (q.den % 1009 ≠ 0) &&
    Nat.beq (needCentreMod53 i j0 p.1 p.2)
      ((intMod1009 q.num * powModFast (q.den % 1009) 1007) % 1009)

private theorem checkNeedCentreTable53_true : checkNeedCentreTable53 = true := by decide +kernel

private theorem needCentre_53_indep (i j0 x y r h : ℕ) :
    needCentre 5 3 ⟨i, j0, x, y, r, 0, h⟩ = needCentre 5 3 ⟨i, j0, x, y, 0, 0, 0⟩ := rfl

theorem needCentre_53_den_ne_of_valid (bs : BRowSpec) (hdom : validBSpecDomain bs = true)
    (hx : bs.x ≠ 0) :
    (needCentre 5 3 ⟨bs.i, bs.j0, bs.x, bs.y, bs.r, 0, bs.h⟩).den % 1009 ≠ 0 := by
  rw [needCentre_53_indep]
  unfold validBSpecDomain at hdom
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
  have hsub := hdom.2.resolve_left hx
  have hi : bs.i ∈ ([2, 3, 4] : List ℕ) := by
    have := hsub.1.1; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hj : bs.j0 ∈ ([1, 2] : List ℕ) := by
    have := hsub.1.2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hp : (bs.x, bs.y) ∈ ([(1,1),(1,2),(1,3),(1,4),(2,1)] : List (ℕ × ℕ)) := by
    rcases hsub.2 with ⟨hx1, hy⟩ | ⟨hx2, hy1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hx1, true_and]
      omega
    · simp [hx2, hy1]
  have h1 := List.all_eq_true.mp checkNeedCentreTable53_true bs.i hi
  have h2 := List.all_eq_true.mp h1 bs.j0 hj
  have h3 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h2 (bs.x, bs.y) hp)
  exact of_decide_eq_true h3.1

/-- Zero-`ℚ` version of `bScaledZMod` valid on `validBSpecDomain`. -/
def bScaledZModFast (bs : BRowSpec) (s : ℕ) : ℕ :=
  if bs.x = 0 then (if s = bs.h then 1 else 0)
  else if bs.h ≤ s then
    let zm := needCentreMod53 bs.i bs.j0 bs.x bs.y
    (s.choose bs.h % 1009) * powModFast zm (s - bs.h) % 1009
  else 0

theorem bScaledZModFast_eq (bs : BRowSpec) (hdom : validBSpecDomain bs = true) (s : ℕ) :
    bScaledZModFast bs s = bScaledZMod bs s := by
  unfold bScaledZModFast bScaledZMod
  by_cases hx : bs.x = 0
  · simp [hx]
  · simp only [hx, ite_false]
    by_cases hs : bs.h ≤ s
    · simp only [hs, ite_true]
      rw [needCentre_53_indep]
      unfold validBSpecDomain at hdom
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
      have hsub := hdom.2.resolve_left hx
      have hi : bs.i ∈ ([2, 3, 4] : List ℕ) := by
        have := hsub.1.1; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hj : bs.j0 ∈ ([1, 2] : List ℕ) := by
        have := hsub.1.2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hp : (bs.x, bs.y) ∈ ([(1,1),(1,2),(1,3),(1,4),(2,1)] : List (ℕ × ℕ)) := by
        rcases hsub.2 with ⟨hx1, hy⟩ | ⟨hx2, hy1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hx1, true_and]
          omega
        · simp [hx2, hy1]
      have h1 := List.all_eq_true.mp checkNeedCentreTable53_true bs.i hi
      have h2 := List.all_eq_true.mp h1 bs.j0 hj
      have h3 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h2 (bs.x, bs.y) hp)
      rw [Nat.beq_eq.mp h3.2]
    · simp [hs]

def checkKernelBSpecTreeFast (specs : List BRowSpec) (cTree : BTree ℕ) : Bool :=
  specs.all fun bs =>
    Nat.beq (dotGroupZTree bs.i bs.r bs.t ((List.range 14).map (bScaledZModFast bs)) cTree % 1009) 0

theorem checkKernelBSpec_of_treeFast (specs : List BRowSpec) (cTree : BTree ℕ)
    (hcD : cTree.isDepth 10 = true)
    (hdom : ∀ bs ∈ specs, validBSpecDomain bs = true)
    (h : checkKernelBSpecTreeFast specs cTree = true) :
    checkKernelBSpec specs (cTree.toList.take 770) = true := by
  apply checkKernelBSpec_of_tree specs cTree hcD
  · intro bs hbs
    have hd := hdom bs hbs
    unfold validBSpecDomain at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd.1
  · unfold checkKernelBSpecTreeFast at h
    unfold checkKernelBSpecTree
    apply List.all_eq_true.mpr
    intro bs hbs
    have hmap : (List.range 14).map (bScaledZModFast bs) = (List.range 14).map (bScaledZMod bs) := by
      apply List.map_congr_left; intro s _
      exact bScaledZModFast_eq bs (hdom bs hbs) s
    have hh := List.all_eq_true.mp h bs hbs
    rwa [hmap] at hh

theorem expectedBSpecs_valid : ∀ bs ∈ expectedBSpecs, validBSpecDomain bs = true := by
  have hall : expectedBSpecs.all validBSpecDomain = true := by decide +kernel
  exact fun bs hbs => List.all_eq_true.mp hall bs hbs

theorem pivotEquivOfLists_inr_val (N R free : ℕ) (pivL freeL invPiv : List Nat)
    (h : checkPivotMap N R free pivL freeL invPiv = true) (f : Fin free) :
    (pivotEquivOfLists N R free pivL freeL invPiv h (Sum.inr f)).val = freeL.getD f.val N := by
  rfl

/-- Check `checkPivotMap` using depth-`10` `BTree`s (`N ≤ 1024`). -/
def checkPivotMapFast (N R free : ℕ) (pivL freeL invPiv : List Nat) : Bool :=
  let tp := BTree.ofListAux N 10 pivL
  let tf := BTree.ofListAux N 10 freeL
  let ti := BTree.ofListAux N 10 invPiv
  Nat.beq pivL.length R && Nat.beq freeL.length free &&
  Nat.beq invPiv.length N && Nat.beq (R + free) N &&
  (List.range R).all (fun i =>
    let j := BTree.get 10 tp i N
    decide (j < N) && Nat.beq (BTree.get 10 ti j N) i) &&
  (List.range free).all (fun i =>
    let j := BTree.get 10 tf i N
    decide (j < N) && Nat.beq (BTree.get 10 ti j N) (R + i)) &&
  (List.range N).all (fun j =>
    let idx := BTree.get 10 ti j N
    decide (idx < N) &&
    if idx < R then Nat.beq (BTree.get 10 tp idx N) j
    else Nat.beq (BTree.get 10 tf (idx - R) N) j)

theorem checkPivotMap_of_fast (N R free : ℕ) (hN : N ≤ 1024) (pivL freeL invPiv : List Nat)
    (h : checkPivotMapFast N R free pivL freeL invPiv = true) :
    checkPivotMap N R free pivL freeL invPiv = true := by
  unfold checkPivotMapFast at h
  unfold checkPivotMap
  simp only [Bool.and_eq_true, Nat.beq_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hpL, hfL⟩, hiL⟩, hsum⟩, hR⟩, hF⟩, hInv⟩ := h
  refine ⟨⟨⟨⟨⟨⟨hpL, hfL⟩, hiL⟩, hsum⟩, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr; intro i hi
    have hiR : i < R := List.mem_range.mp hi
    have hf := List.all_eq_true.mp hR i hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hf ⊢
    rw [BTree.ofListAux_get N 10 pivL i (by omega)] at hf
    have hj : pivL.getD i N < N := of_decide_eq_true hf.1
    rw [BTree.ofListAux_get N 10 invPiv (pivL.getD i N) (by omega)] at hf
    exact hf
  · apply List.all_eq_true.mpr; intro i hi
    have hiF : i < free := List.mem_range.mp hi
    have hf := List.all_eq_true.mp hF i hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hf ⊢
    rw [BTree.ofListAux_get N 10 freeL i (by omega)] at hf
    have hj : freeL.getD i N < N := of_decide_eq_true hf.1
    rw [BTree.ofListAux_get N 10 invPiv (freeL.getD i N) (by omega)] at hf
    exact hf
  · apply List.all_eq_true.mpr; intro j hj
    have hjN : j < N := List.mem_range.mp hj
    have hf := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hInv j hj)
    rw [BTree.ofListAux_get N 10 invPiv j (by omega)] at hf
    have hidx : invPiv.getD j N < N := of_decide_eq_true hf.1
    have hf2 := hf.2
    by_cases hlt : invPiv.getD j N < R
    · rw [ite_eq_left hlt] at hf2 ⊢
      rw [BTree.ofListAux_get N 10 pivL (invPiv.getD j N) (by omega)] at hf2
      exact hf2
    · rw [ite_eq_right hlt] at hf2 ⊢
      rw [BTree.ofListAux_get N 10 freeL (invPiv.getD j N - R) (by omega)] at hf2
      exact hf2

end
end Conjectures.Erdos.P931.IntegerBernsteinChecks

#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkBernIdentity_true
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.bin_eq_bern_sum
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.bspecEntry_eq_collapsed_sum
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.intEntry_53_eq_bern_sum
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.homogeneousCoverCheck_of_bspec
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.evalSparseList_scaleSparse
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.evalSparseList_mergeTwo
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.evalSparseList_mergeFold
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.b5Inv_mul_b5
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.bspecEntry_mod_eq_factor
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.b5Inv_bernLift
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.sum_bernLift_eq
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.evalSparseList_makeDERow
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.evalSparseList_makeB5InvRow
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkLURowMerge_sound
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.zero_of_lu_770
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.bernLift_eq_cList
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.dotGroupZ_sound
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.row_zero_of_dotGroupZ
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.deRow_zero_of_group_comb
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkBernSupportFast_true
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkBSpecCover_of_groupCover
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.BTree.ofListAux_get
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.BTree.get_eq_take_getD
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkPermInv_of_fast
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkLURowMerge_of_tree
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkLURowMerge_of_take
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.dotGroupZTree_eq
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkKernelBSpec_of_tree
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkPivotMap_of_fast
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkBSpecGroupCover_of_expected
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.needCentre_53_den_ne_of_valid
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.bScaledZModFast_eq
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.checkKernelBSpec_of_treeFast
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.expectedBSpecs_valid
#print axioms Conjectures.Erdos.P931.IntegerBernsteinChecks.pivotEquivOfLists_inr_val
