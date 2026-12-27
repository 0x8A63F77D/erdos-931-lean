module
public import Erdos931.Integer.IntegerFastChecks
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# Fast structural, collapsed-row, and sharded-LU checks for multi-system integer slopes

Supports arbitrary frozen ordinary templates `(n, A, B, ep, cp)` with `0 < A, 0 < B`,
`ep, cp ∈ {0, 1}`, and `k, l ≤ 504`, `n < 1009`. Reuses `IntegerFastChecks` and
preserves exact `MonomialSystem`, full `Need` coverage, all kernel vector checks,
and the original `no_centered` theorem signature.

Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used;
no `sorry`, no `native_decide`, and no `maxRecDepth` / `maxHeartbeats` increase.
-/
namespace Conjectures.Erdos.P931.IntegerMultiChecks
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-! ### 1. General row specification (ordinary + collapsed `s = t` rows) -/

/-- Describes a row of a frozen compressed matrix `U`.
- `x ≠ 0`: genuine `intEntry k l ⟨i, j, x, y, r, d, t⟩`.
- `x = 0`: collapsed row picking out degree `s = t` with `z = 0`. -/
structure RowSpec where
  i : ℕ
  j : ℕ
  r : ℕ
  d : ℕ
  t : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

def specEntry (k l n : ℕ) (rs : RowSpec) (m : Col n) : ℤ :=
  if rs.x = 0 then
    if m.s = rs.t then bin m.u rs.r (labelZ k rs.i) * bin m.v rs.d (labelZ l rs.j) else 0
  else
    intEntry k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩ m

private theorem neg_one_pow_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := Nat.even_iff.mpr (by rw [← h]; exact Nat.even_iff.mp ha)
    rw [ha.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd b := Nat.odd_iff.mpr (by rw [← h]; exact Nat.odd_iff.mp ha)
    rw [ha.neg_one_pow, hb.neg_one_pow]

private theorem bin_neg (u r : ℕ) (z : ℤ) :
    bin u r (-z) = (-1 : ℤ) ^ (u - r) * bin u r z := by
  unfold bin
  rw [neg_eq_neg_one_mul z, mul_pow]
  ring

theorem needCentre_reflect_i {k l i j x y r d t : ℕ} (hi : i < k) (_hj : j < l) :
    needCentre k l ⟨k - 1 - i, j, x, y, r, d, t⟩ =
      (-1 : ℚ) ^ (k - 1) * needCentre k l ⟨i, j, x, y, r, d, t⟩ := by
  unfold needCentre centre
  have hri : k - 1 - i < k := by omega
  rw [← tagZ_eq_labelWeight hri, ← tagZ_eq_labelWeight hi, tagZ_reflect hi]
  push_cast
  ring

theorem needCentre_reflect_j {k l i j x y r d t : ℕ} (_hi : i < k) (hj : j < l) :
    needCentre k l ⟨i, l - 1 - j, x, y, r, d, t⟩ =
      (-1 : ℚ) ^ (l - 1) * needCentre k l ⟨i, j, x, y, r, d, t⟩ := by
  unfold needCentre centre
  have hrj : l - 1 - j < l := by omega
  rw [← tagZ_eq_labelWeight hrj, ← tagZ_eq_labelWeight hj, tagZ_reflect hj]
  rcases Nat.even_or_odd (l - 1) with he | ho
  · rw [he.neg_one_pow]; push_cast; simp [he.neg_one_pow]
  · rw [ho.neg_one_pow]; push_cast; simp [ho.neg_one_pow, div_neg]

def signI (ep k : ℕ) (rs : RowSpec) : ℤ :=
  if (ep + rs.r + (k - 1) * rs.t) % 2 = 0 then 1 else -1

def signJ (cp l : ℕ) (rs : RowSpec) : ℤ :=
  if (cp + rs.d + (l - 1) * rs.t) % 2 = 0 then 1 else -1

private theorem sign_eq_neg_one_pow (e : ℕ) :
    (if e % 2 = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ e := by
  rcases Nat.even_or_odd e with he | ho
  · have h := Nat.even_iff.mp he; simp [h, he.neg_one_pow]
  · have h := Nat.odd_iff.mp ho; simp [h, ho.neg_one_pow]

theorem specEntry_reflect_i {k l n ep : ℕ} (rs : RowSpec) (hi : rs.i < k) (hj : rs.j < l)
    (m : Col n) (hpar : (m.u + (k - 1) * m.s) % 2 = ep % 2) :
    specEntry k l n { rs with i := k - 1 - rs.i } m =
      signI ep k rs * specEntry k l n rs m := by
  unfold specEntry signI
  rw [sign_eq_neg_one_pow]
  by_cases hx : rs.x = 0
  · simp only [hx, ite_true]
    by_cases hs : m.s = rs.t
    · simp only [hs, ite_true, labelZ_reflect hi, bin_neg]
      by_cases hr : rs.r ≤ m.u
      · have hmod : (m.u - rs.r) % 2 = (ep + rs.r + (k - 1) * rs.t) % 2 := by
          rw [← hs] at *; omega
        rw [neg_one_pow_mod_two hmod]; ring
      · simp [bin, Nat.choose_eq_zero_of_lt (by omega : m.u < rs.r)]
    · simp [hs]
  · simp only [hx, ite_false]
    unfold intEntry
    by_cases ht : rs.t ≤ m.s
    · simp only [ht, ite_true, labelZ_reflect hi, bin_neg]
      have hz := needCentre_reflect_i (k := k) (l := l) (x := rs.x) (y := rs.y)
        (r := rs.r) (d := rs.d) (t := rs.t) hi hj
      rw [hz]
      by_cases hr : rs.r ≤ m.u
      · rcases Nat.even_or_odd (k - 1) with he | ho
        · rw [he.neg_one_pow, one_mul]
          have hmod : (m.u - rs.r) % 2 = (ep + rs.r + (k - 1) * rs.t) % 2 := by
            have hk0 : (k - 1) % 2 = 0 := Nat.even_iff.mp he
            have h1 : ((k - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hk0, zero_mul, Nat.zero_mod]
            have h2 : ((k - 1) * rs.t) % 2 = 0 := by rw [Nat.mul_mod, hk0, zero_mul, Nat.zero_mod]
            omega
          rw [neg_one_pow_mod_two hmod]; ring
        · rw [ho.neg_one_pow, neg_one_mul, Rat.neg_num, Rat.neg_den]
          rw [neg_eq_neg_one_mul ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num),
            mul_pow]
          have hmod : ((m.u - rs.r) + (m.s - rs.t)) % 2 = (ep + rs.r + (k - 1) * rs.t) % 2 := by
            have hk1 : (k - 1) % 2 = 1 := Nat.odd_iff.mp ho
            have h1 : ((k - 1) * m.s) % 2 = m.s % 2 := by rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod]
            have h2 : ((k - 1) * rs.t) % 2 = rs.t % 2 := by rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod]
            omega
          calc
            (-1 : ℤ) ^ (m.u - rs.r) * bin m.u rs.r (labelZ k rs.i) *
                bin m.v rs.d (labelZ l rs.j) * (m.s.choose rs.t : ℤ) *
                ((-1 : ℤ) ^ (m.s - rs.t) *
                  (needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num ^ (m.s - rs.t)) *
                ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).den : ℤ) ^ (n - m.s)
              = (-1 : ℤ) ^ ((m.u - rs.r) + (m.s - rs.t)) *
                (bin m.u rs.r (labelZ k rs.i) * bin m.v rs.d (labelZ l rs.j) *
                  (m.s.choose rs.t : ℤ) *
                  (needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num ^ (m.s - rs.t) *
                  ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).den : ℤ) ^ (n - m.s)) := by
                rw [pow_add]; ring
            _ = _ := by rw [neg_one_pow_mod_two hmod]
      · simp [bin, Nat.choose_eq_zero_of_lt (by omega : m.u < rs.r)]
    · simp [ht]

theorem specEntry_reflect_j {k l n cp : ℕ} (rs : RowSpec) (hi : rs.i < k) (hj : rs.j < l)
    (m : Col n) (hpar : (m.v + (l - 1) * m.s) % 2 = cp % 2) :
    specEntry k l n { rs with j := l - 1 - rs.j } m =
      signJ cp l rs * specEntry k l n rs m := by
  unfold specEntry signJ
  rw [sign_eq_neg_one_pow]
  by_cases hx : rs.x = 0
  · simp only [hx, ite_true]
    by_cases hs : m.s = rs.t
    · simp only [hs, ite_true, labelZ_reflect hj, bin_neg]
      by_cases hd : rs.d ≤ m.v
      · have hmod : (m.v - rs.d) % 2 = (cp + rs.d + (l - 1) * rs.t) % 2 := by
          rw [← hs] at *; omega
        rw [neg_one_pow_mod_two hmod]; ring
      · simp [bin, Nat.choose_eq_zero_of_lt (by omega : m.v < rs.d)]
    · simp [hs]
  · simp only [hx, ite_false]
    unfold intEntry
    by_cases ht : rs.t ≤ m.s
    · simp only [ht, ite_true, labelZ_reflect hj, bin_neg]
      have hz := needCentre_reflect_j (k := k) (l := l) (x := rs.x) (y := rs.y)
        (r := rs.r) (d := rs.d) (t := rs.t) hi hj
      rw [hz]
      by_cases hd : rs.d ≤ m.v
      · rcases Nat.even_or_odd (l - 1) with he | ho
        · rw [he.neg_one_pow, one_mul]
          have hmod : (m.v - rs.d) % 2 = (cp + rs.d + (l - 1) * rs.t) % 2 := by
            have hl0 : (l - 1) % 2 = 0 := Nat.even_iff.mp he
            have h1 : ((l - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hl0, zero_mul, Nat.zero_mod]
            have h2 : ((l - 1) * rs.t) % 2 = 0 := by rw [Nat.mul_mod, hl0, zero_mul, Nat.zero_mod]
            omega
          rw [neg_one_pow_mod_two hmod]; ring
        · rw [ho.neg_one_pow, neg_one_mul, Rat.neg_num, Rat.neg_den]
          rw [neg_eq_neg_one_mul ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num),
            mul_pow]
          have hmod : ((m.v - rs.d) + (m.s - rs.t)) % 2 = (cp + rs.d + (l - 1) * rs.t) % 2 := by
            have hl1 : (l - 1) % 2 = 1 := Nat.odd_iff.mp ho
            have h1 : ((l - 1) * m.s) % 2 = m.s % 2 := by rw [Nat.mul_mod, hl1, one_mul, Nat.mod_mod]
            have h2 : ((l - 1) * rs.t) % 2 = rs.t % 2 := by rw [Nat.mul_mod, hl1, one_mul, Nat.mod_mod]
            omega
          calc
            bin m.u rs.r (labelZ k rs.i) *
                ((-1 : ℤ) ^ (m.v - rs.d) * bin m.v rs.d (labelZ l rs.j)) *
                (m.s.choose rs.t : ℤ) *
                ((-1 : ℤ) ^ (m.s - rs.t) *
                  (needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num ^ (m.s - rs.t)) *
                ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).den : ℤ) ^ (n - m.s)
              = (-1 : ℤ) ^ ((m.v - rs.d) + (m.s - rs.t)) *
                (bin m.u rs.r (labelZ k rs.i) * bin m.v rs.d (labelZ l rs.j) *
                  (m.s.choose rs.t : ℤ) *
                  (needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).num ^ (m.s - rs.t) *
                  ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).den : ℤ) ^ (n - m.s)) := by
                rw [pow_add]; ring
            _ = _ := by rw [neg_one_pow_mod_two hmod]
      · simp [bin, Nat.choose_eq_zero_of_lt (by omega : m.v < rs.d)]
    · simp [ht]

/-- Collapsed row expansion: any ordinary `intEntry` is an exact integer
linear combination of the `s = h` collapsed rows for `t ≤ h ≤ n`. -/
theorem intEntry_eq_collapsed_sum {k l n : ℕ} (a : Need) (m : Col n) :
    intEntry k l a m =
      ((List.range (n + 1 - a.t)).map fun off =>
        let h := a.t + off
        let q := needCentre k l a
        (h.choose a.t : ℤ) * q.num ^ (h - a.t) * (q.den : ℤ) ^ (n - h) *
          specEntry k l n ⟨a.i, a.j, a.r, a.d, h, 0, 0⟩ m).sum := by
  have hs_le : m.s ≤ n := m.bound
  have hsingle : ∀ (xs : List ℕ) (f : ℕ → ℤ) (s : ℕ),
      (∀ x ∈ xs, x ≠ s → f x = 0) →
      xs.Nodup →
      (xs.map f).sum = if s ∈ xs then f s else 0 := by
    intro xs f s hzero hnd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hxs : x = s
      · subst hxs
        have hrest : (xs.map f).sum = 0 := by
          rw [ih (fun y hy => hzero y (by simp [hy])) hnd.2]
          simp [hnd.1]
        simp [hrest]
      · have hfx : f x = 0 := hzero x (by simp) hxs
        rw [hfx, zero_add, ih (fun y hy => hzero y (by simp [hy])) hnd.2]
        have : s ≠ x := fun h => hxs h.symm
        simp [this]
  have hsum := hsingle (List.range (n + 1 - a.t))
    (fun off =>
      let h := a.t + off
      let q := needCentre k l a
      (h.choose a.t : ℤ) * q.num ^ (h - a.t) * (q.den : ℤ) ^ (n - h) *
        specEntry k l n ⟨a.i, a.j, a.r, a.d, h, 0, 0⟩ m)
    (m.s - a.t)
    (by
      intro off _ hne
      unfold specEntry
      by_cases hts : a.t ≤ m.s
      · have : m.s ≠ a.t + off := by omega
        simp [this]
      · have : m.s ≠ a.t + off := by omega
        simp [this])
    List.nodup_range
  rw [hsum]
  by_cases hts : a.t ≤ m.s
  · have hmem : m.s - a.t ∈ List.range (n + 1 - a.t) := List.mem_range.mpr (by omega)
    rw [ite_eq_left hmem]
    unfold specEntry intEntry
    simp only [hts, ite_true, show a.t + (m.s - a.t) = m.s by omega]
    ring
  · unfold intEntry
    rw [ite_eq_right hts]
    split_ifs with hm
    · unfold specEntry
      have : m.s ≠ a.t + (m.s - a.t) := by omega
      simp [this]
    · rfl

/-! ### 2. Structural full `Need` cover check for arbitrary `(n, A, B, ep, cp)` -/

def checkColParitiesN {n : ℕ} (k l ep cp : ℕ) (cs : List (Col n)) : Bool :=
  cs.all fun c =>
    Nat.beq ((c.u + (k - 1) * c.s) % 2) (ep % 2) &&
    Nat.beq ((c.v + (l - 1) * c.s) % 2) (cp % 2)

def isZeroRow (k l ep cp : ℕ) (a : Need) : Bool :=
  (Nat.beq (2 * a.i + 1) k && !(Nat.beq (a.r % 2) (ep % 2))) ||
  (Nat.beq (2 * a.j + 1) l && !(Nat.beq (a.d % 2) (cp % 2)))

private theorem intEntry_eq_zero_of_isZeroRow {k l n ep cp : ℕ} (a : Need) (m : Col n)
    (hpar : ((m.u + (k - 1) * m.s) % 2 = ep % 2) ∧ ((m.v + (l - 1) * m.s) % 2 = cp % 2))
    (hz : isZeroRow k l ep cp a = true) :
    intEntry k l a m = 0 := by
  unfold isZeroRow at hz
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hz
  unfold intEntry bin
  rcases hz with ⟨hi, hr⟩ | ⟨hj, hd⟩
  · have hr' : a.r % 2 ≠ ep % 2 := fun h => by simp [h] at hr
    have hlab : labelZ k a.i = 0 := by unfold labelZ; omega
    have hkeven : (k - 1) % 2 = 0 := by omega
    have hu : m.u % 2 = ep % 2 := by
      have h1 : (m.u + (k - 1) * m.s) % 2 = ep % 2 := hpar.1
      have h2 : ((k - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hkeven, zero_mul, Nat.zero_mod]
      rw [Nat.add_mod, h2, add_zero, Nat.mod_mod] at h1
      exact h1
    have hterm : (m.u.choose a.r : ℤ) * (0 : ℤ) ^ (m.u - a.r) = 0 := by
      by_cases hlt : m.u < a.r
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · rw [zero_pow (by omega : m.u - a.r ≠ 0), mul_zero]
    rw [hlab, hterm]
    split_ifs <;> simp
  · have hd' : a.d % 2 ≠ cp % 2 := fun h => by simp [h] at hd
    have hlab : labelZ l a.j = 0 := by unfold labelZ; omega
    have hleven : (l - 1) % 2 = 0 := by omega
    have hv : m.v % 2 = cp % 2 := by
      have h1 : (m.v + (l - 1) * m.s) % 2 = cp % 2 := hpar.2
      have h2 : ((l - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hleven, zero_mul, Nat.zero_mod]
      rw [Nat.add_mod, h2, add_zero, Nat.mod_mod] at h1
      exact h1
    have hterm : (m.v.choose a.d : ℤ) * (0 : ℤ) ^ (m.v - a.d) = 0 := by
      by_cases hlt : m.v < a.d
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · rw [zero_pow (by omega : m.v - a.d ≠ 0), mul_zero]
    rw [hlab, hterm]
    split_ifs <;> simp

def specComb {R : ℕ} (k l n ep cp : ℕ)
    (refI : ℕ → ℕ) (refJ : ℕ → ℕ)
    (isCollapsed : Need → Bool)
    (entryIdx : Need → Fin R)
    (colIdx : ℕ → ℕ → ℕ → ℕ → ℕ → Fin R)
    (a : Need) : List (Fin R × ℚ) :=
  if isZeroRow k l ep cp a then []
  else
    let ri := refI a.i
    let rj := refJ a.j
    let ra : Need := ⟨ri, rj, a.x, a.y, a.r, a.d, a.t⟩
    let sgnI : ℤ := if ri = a.i then 1 else signI ep k ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩
    let sgnJ : ℤ := if rj = a.j then 1 else signJ cp l ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩
    let sgn : ℤ := sgnI * sgnJ
    if isCollapsed ra then
      let q := needCentre k l ra
      (List.range (n + 1 - a.t)).map fun off =>
        let h := a.t + off
        (colIdx ri rj a.r a.d h,
          ((sgn * (h.choose a.t : ℤ) * q.num ^ (h - a.t) * (q.den : ℤ) ^ (n - h) : ℤ) : ℚ))
    else
      [(entryIdx ra, (sgn : ℚ))]

def checkSpecCover {R : ℕ} (k l n A B ep cp : ℕ)
    (repSpec : Fin R → RowSpec)
    (refI : ℕ → ℕ) (refJ : ℕ → ℕ)
    (isCollapsed : Need → Bool)
    (entryIdx : Need → Fin R)
    (colIdx : ℕ → ℕ → ℕ → ℕ → ℕ → Fin R) : Bool :=
  (needs k l n A B).all fun a =>
    if isZeroRow k l ep cp a then true
    else
      let ri := refI a.i
      let rj := refJ a.j
      let ra : Need := ⟨ri, rj, a.x, a.y, a.r, a.d, a.t⟩
      (Nat.beq ri a.i || Nat.beq ri (k - 1 - a.i)) &&
      (Nat.beq rj a.j || Nat.beq rj (l - 1 - a.j)) &&
      decide (ri < k ∧ rj < l ∧ a.i < k ∧ a.j < l) &&
      if isCollapsed ra then
        (List.range (n + 1 - a.t)).all fun off =>
          let h := a.t + off
          let rs := repSpec (colIdx ri rj a.r a.d h)
          Nat.beq rs.i ri && Nat.beq rs.j rj && Nat.beq rs.r a.r && Nat.beq rs.d a.d &&
          Nat.beq rs.t h && Nat.beq rs.x 0 && Nat.beq rs.y 0
      else
        let rs := repSpec (entryIdx ra)
        Nat.beq rs.i ri && Nat.beq rs.j rj && Nat.beq rs.r a.r && Nat.beq rs.d a.d &&
        Nat.beq rs.t a.t && Nat.beq rs.x a.x && Nat.beq rs.y a.y

theorem homogeneousCoverCheck_of_spec {n N R : ℕ} (k l A B ep cp : ℕ)
    (cols : Fin N → Col n)
    (repSpec : Fin R → RowSpec)
    (refI : ℕ → ℕ) (refJ : ℕ → ℕ)
    (isCollapsed : Need → Bool)
    (entryIdx : Need → Fin R)
    (colIdx : ℕ → ℕ → ℕ → ℕ → ℕ → Fin R)
    (hpar : ∀ c : Fin N,
      ((cols c).u + (k - 1) * (cols c).s) % 2 = ep % 2 ∧
      ((cols c).v + (l - 1) * (cols c).s) % 2 = cp % 2)
    (hcov : checkSpecCover k l n A B ep cp repSpec refI refJ isCollapsed entryIdx colIdx = true) :
    homogeneousCoverCheck k l A B cols
      (fun r j => specEntry k l n (repSpec r) (cols j))
      (specComb k l n ep cp refI refJ isCollapsed entryIdx colIdx) = true := by
  unfold homogeneousCoverCheck
  apply List.all_eq_true.mpr
  intro a ha
  apply decide_eq_true
  intro j
  have hchk := List.all_eq_true.mp hcov a ha
  by_cases hz : isZeroRow k l ep cp a = true
  · unfold specComb combine
    simp only [hz, ite_true, List.map_nil, List.sum_nil]
    rw [intEntry_eq_zero_of_isZeroRow a (cols j) (hpar j) hz, Int.cast_zero]
  · have hzf : isZeroRow k l ep cp a = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ite_false] at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hriEq, hrjEq⟩, hbounds⟩, hbody⟩ := hchk
    obtain ⟨hriLt, hrjLt, hiLt, hjLt⟩ := hbounds
    set ri := refI a.i
    set rj := refJ a.j
    set ra : Need := ⟨ri, rj, a.x, a.y, a.r, a.d, a.t⟩
    set sgnI : ℤ := if ri = a.i then 1 else signI ep k ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩
    set sgnJ : ℤ := if rj = a.j then 1 else signJ cp l ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩
    have ⟨hpU, hpV⟩ := hpar j
    have hxpos : a.x ≠ 0 := by
      have : 0 < a.x := by
        unfold needs at ha
        obtain ⟨x, _, ha⟩ := List.mem_flatMap.mp ha
        obtain ⟨y, _, ha⟩ := List.mem_flatMap.mp ha
        split_ifs at ha with hxy
        · obtain ⟨r, _, ha⟩ := List.mem_flatMap.mp ha
          obtain ⟨d, _, ha⟩ := List.mem_flatMap.mp ha
          obtain ⟨t, _, ha⟩ := List.mem_flatMap.mp ha
          obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
          obtain ⟨j', _, rfl⟩ := List.mem_map.mp ha
          exact hxy.1
        · simp at ha
      omega
    have hrefl : intEntry k l a (cols j) = sgnI * sgnJ * intEntry k l ra (cols j) := by
      have hs1 : specEntry k l n ⟨a.i, rj, a.r, a.d, a.t, a.x, a.y⟩ (cols j) =
          sgnI * specEntry k l n ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩ (cols j) := by
        dsimp only [sgnI]
        rcases hriEq with h | h
        · simp [h]
        · by_cases heq : ri = a.i
          · simp [heq]
          · simp only [heq, ite_false]
            have hsub : k - 1 - ri = a.i := by omega
            have := specEntry_reflect_i (k := k) (l := l) (n := n) (ep := ep)
              ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩ hriLt hrjLt (cols j) hpU
            simpa only [hsub] using this
      have hs2 : specEntry k l n ⟨a.i, a.j, a.r, a.d, a.t, a.x, a.y⟩ (cols j) =
          sgnJ * specEntry k l n ⟨a.i, rj, a.r, a.d, a.t, a.x, a.y⟩ (cols j) := by
        dsimp only [sgnJ]
        rcases hrjEq with h | h
        · simp [h]
        · by_cases heq : rj = a.j
          · simp [heq]
          · simp only [heq, ite_false]
            have hsub : l - 1 - rj = a.j := by omega
            have := specEntry_reflect_j (k := k) (l := l) (n := n) (cp := cp)
              ⟨a.i, rj, a.r, a.d, a.t, a.x, a.y⟩ hiLt hrjLt (cols j) hpV
            simpa only [hsub, signJ] using this
      have hL : specEntry k l n ⟨a.i, a.j, a.r, a.d, a.t, a.x, a.y⟩ (cols j) = intEntry k l a (cols j) := by
        unfold specEntry; simp [hxpos]
      have hR : specEntry k l n ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩ (cols j) = intEntry k l ra (cols j) := by
        unfold specEntry; simp [hxpos, ra]
      rw [← hL, ← hR, hs2, hs1]; ring
    rw [hrefl]
    unfold specComb combine
    simp only [hzf, Bool.false_eq_true, ite_false]
    by_cases hc : isCollapsed ra = true
    · simp only [hc, ite_true] at hbody
      have hcomb_eq : (if isCollapsed { i := refI a.i, j := refJ a.j, x := a.x, y := a.y, r := a.r, d := a.d, t := a.t } = true then
          (List.range (n + 1 - a.t)).map fun off =>
            (colIdx ri rj a.r a.d (a.t + off),
              ((sgnI * sgnJ * ((a.t + off).choose a.t : ℤ) * (needCentre k l ra).num ^ (a.t + off - a.t) *
                ((needCentre k l ra).den : ℤ) ^ (n - (a.t + off)) : ℤ) : ℚ))
        else [(entryIdx ra, ((sgnI * sgnJ : ℤ) : ℚ))]) =
        (List.range (n + 1 - a.t)).map fun off =>
          (colIdx ri rj a.r a.d (a.t + off),
            ((sgnI * sgnJ * ((a.t + off).choose a.t : ℤ) * (needCentre k l ra).num ^ (a.t + off - a.t) *
              ((needCentre k l ra).den : ℤ) ^ (n - (a.t + off)) : ℤ) : ℚ)) := ite_eq_left hc
      rw [hcomb_eq, List.map_map, intEntry_eq_collapsed_sum ra (cols j)]
      rw [Int.cast_mul, Int.cast_list_sum, List.map_map]
      have hmul_sum : ∀ (c : ℚ) (xs : List ℚ), c * xs.sum = (xs.map (c * ·)).sum := by
        intro c xs; induction xs with | nil => simp | cons x xs ih => simp [mul_add, ih]
      rw [hmul_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro off hoff
      have hb := List.all_eq_true.mp hbody off hoff
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨hi', hj'⟩, hr'⟩, hd'⟩, ht'⟩, hx'⟩, hy'⟩ := hb
      have hrs : repSpec (colIdx ri rj a.r a.d (a.t + off)) = ⟨ri, rj, a.r, a.d, a.t + off, 0, 0⟩ := by
        cases h : repSpec (colIdx ri rj a.r a.d (a.t + off))
        simp only [h] at hi' hj' hr' hd' ht' hx' hy'
        subst hi' hj' hr' hd' ht' hx' hy'
        rfl
      simp only [Function.comp_apply, hrs, ra]
      push_cast; ring
    · have hcf : isCollapsed ra = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ite_false] at hbody
      simp only [Bool.and_eq_true, Nat.beq_eq] at hbody
      obtain ⟨⟨⟨⟨⟨⟨hi', hj'⟩, hr'⟩, hd'⟩, ht'⟩, hx'⟩, hy'⟩ := hbody
      have hrs : repSpec (entryIdx ra) = ⟨ri, rj, a.r, a.d, a.t, a.x, a.y⟩ := by
        cases h : repSpec (entryIdx ra)
        simp only [h] at hi' hj' hr' hd' ht' hx' hy'
        subst hi' hj' hr' hd' ht' hx' hy'
        rfl
      have hcomb_eq : (if isCollapsed { i := refI a.i, j := refJ a.j, x := a.x, y := a.y, r := a.r, d := a.d, t := a.t } = true then
          (List.range (n + 1 - a.t)).map fun off =>
            (colIdx ri rj a.r a.d (a.t + off),
              ((sgnI * sgnJ * ((a.t + off).choose a.t : ℤ) * (needCentre k l ra).num ^ (a.t + off - a.t) *
                ((needCentre k l ra).den : ℤ) ^ (n - (a.t + off)) : ℤ) : ℚ))
        else [(entryIdx ra, ((sgnI * sgnJ : ℤ) : ℚ))]) =
        [(entryIdx ra, ((sgnI * sgnJ : ℤ) : ℚ))] := by rw [hcf]; rfl
      rw [hcomb_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrs]
      unfold specEntry
      simp only [hxpos, ite_false, ra, Int.cast_mul]

/-! ### 3. General row scaling into `< 1009` modular entries -/

def rowScaleSpec (k l n : ℕ) (rs : RowSpec) : ZMod 1009 :=
  if rs.x = 0 then 1
  else
    let q := needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩
    (q.den : ZMod 1009) ^ (n - rs.t) *
      (((rs.x : ZMod 1009) * (tagZ l rs.j : ZMod 1009))⁻¹) ^ (n - rs.t)

private theorem x_mod_ne_zero {x : ℕ} (hx0 : 0 < x) (hx : x < 1009) : (x : ZMod 1009) ≠ 0 := by
  intro hz
  have hval : (x : ZMod 1009).val = 0 := by rw [hz]; rfl
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx] at hval
  omega

theorem rowScaleSpec_ne_zero {k l n : ℕ} (rs : RowSpec)
    (hi : rs.i < k) (hj : rs.j < l) (hx : rs.x < 1009)
    (_hk : k ≤ 504) (hl : l ≤ 504) :
    rowScaleSpec k l n rs ≠ 0 := by
  unfold rowScaleSpec
  by_cases h0 : rs.x = 0
  · simp [h0]
  · simp only [h0, ite_false]
    have hxpos : 0 < rs.x := Nat.pos_of_ne_zero h0
    have hxne : (rs.x : ZMod 1009) ≠ 0 := x_mod_ne_zero hxpos hx
    have htL_ne : (tagZ l rs.j : ZMod 1009) ≠ 0 := tagZ_mod_ne_zero hj hl
    have hden_ne : ((needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩).den : ZMod 1009) ≠ 0 := by
      set q := needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩
      have hq : q = ((rs.y : ℚ) * (tagZ k rs.i : ℚ)) / ((rs.x : ℚ) * (tagZ l rs.j : ℚ)) := by
        unfold q needCentre centre
        rw [← tagZ_eq_labelWeight hi, ← tagZ_eq_labelWeight hj]
      have htL_neQ : (rs.x : ℚ) * (tagZ l rs.j : ℚ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr h0) (Int.cast_ne_zero.mpr (tagZ_ne_zero hj))
      have hqden_neQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hmulQ : (q.num : ℚ) * ((rs.x : ℚ) * (tagZ l rs.j : ℚ)) =
          ((rs.y : ℚ) * (tagZ k rs.i : ℚ)) * (q.den : ℚ) := by
        have := (Rat.num_div_den q).trans hq
        have hxQ : (rs.x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have htQ : (tagZ l rs.j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (tagZ_ne_zero hj)
        field_simp [hqden_neQ, hxQ, htQ] at this
        linarith
      have hmulZ : q.num * ((rs.x : ℤ) * tagZ l rs.j) = ((rs.y : ℤ) * tagZ k rs.i) * (q.den : ℤ) := by
        exact_mod_cast hmulQ
      have hmod := congrArg (fun z : ℤ => (z : ZMod 1009)) hmulZ
      intro hdz
      simp only [Int.cast_mul, Int.cast_natCast] at hmod
      rw [hdz, mul_zero] at hmod
      have hnum_zero : (q.num : ZMod 1009) = 0 :=
        (mul_eq_zero.mp hmod).resolve_right (mul_ne_zero hxne htL_ne)
      rcases reduced_pair_mod_nonzero q 1009 with h | h
      · exact h hnum_zero
      · exact h hdz
    exact mul_ne_zero (pow_ne_zero _ hden_ne) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hxne htL_ne)))

def powModFastAux (b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b % 1009 else acc
      powModFastAux (b * b % 1009) fuel (e / 2) acc'

/-- For the bounded certificate exponents use the kernel's natural power operation.
Keep the original fuel-limited behavior on larger inputs. -/
def powModFast (b e : Nat) : Nat :=
  if e < 65536 then b ^ e % 1009 else powModFastAux (b % 1009) 16 e 1

private theorem powModFastAux_sound (b fuel e acc : Nat) (he : e < 2 ^ fuel) :
    (powModFastAux b fuel e acc : ZMod 1009) = (acc : ZMod 1009) * (b : ZMod 1009) ^ e := by
  induction fuel generalizing b e acc with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [powModFastAux]
  | succ fuel ih =>
    unfold powModFastAux
    by_cases h0 : e = 0
    · subst h0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
      have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hhalf, ZMod.natCast_mod, Nat.cast_mul]
      by_cases hodd : e % 2 = 1
      · have hob : (e % 2 == 1) = true := by simp [hodd]
        rw [hob]; simp only [ite_true, ZMod.natCast_mod, Nat.cast_mul]
        have heq : e = 2 * (e / 2) + 1 := by omega
        calc
          (acc : ZMod 1009) * (b : ZMod 1009) * ((b : ZMod 1009) * (b : ZMod 1009)) ^ (e / 2)
            = (acc : ZMod 1009) * ((b : ZMod 1009) ^ 1 * ((b : ZMod 1009) ^ 2) ^ (e / 2)) := by
              rw [sq, pow_one]; ring
          _ = (acc : ZMod 1009) * (b : ZMod 1009) ^ (2 * (e / 2) + 1) := by
              rw [← pow_mul, ← pow_add, add_comm]
          _ = (acc : ZMod 1009) * (b : ZMod 1009) ^ e := by rw [← heq]
      · have hob : (e % 2 == 1) = false := beq_false_of_ne hodd
        rw [hob]; simp only [Bool.false_eq_true, ite_false]
        have heq : e = 2 * (e / 2) := by omega
        calc
          (acc : ZMod 1009) * ((b : ZMod 1009) * (b : ZMod 1009)) ^ (e / 2)
            = (acc : ZMod 1009) * ((b : ZMod 1009) ^ 2) ^ (e / 2) := by rw [sq]
          _ = (acc : ZMod 1009) * (b : ZMod 1009) ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = (acc : ZMod 1009) * (b : ZMod 1009) ^ e := by rw [← heq]

theorem powModFast_sound (b e : Nat) (he : e < 65536) :
    (powModFast b e : ZMod 1009) = (b : ZMod 1009) ^ e := by
  unfold powModFast
  rw [ite_eq_left he, ZMod.natCast_mod, Nat.cast_pow]

def binMod (u r i0 : Nat) : Nat :=
  if u < r then 0 else (u.choose r % 1009) * powModFast i0 (u - r) % 1009

theorem binMod_sound (u r : ℕ) (z : ℤ) (hu : u < 65536) :
    (binMod u r (intMod1009 z) : ZMod 1009) = ((bin u r z : ℤ) : ZMod 1009) := by
  unfold binMod bin
  by_cases h : r ≤ u
  · have hn : ¬ u < r := by omega
    simp only [hn, ite_false, ZMod.natCast_mod, Nat.cast_mul,
      powModFast_sound _ _ (by omega : u - r < 65536), intMod1009_sound]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  · have hl : u < r := by omega
    simp [hl, Nat.choose_eq_zero_of_lt hl]

def scaledEntrySpecNat (n : ℕ) (i0 j0 tK tL : Nat) (rs : RowSpec) (m : Col n) : Nat :=
  if rs.x = 0 then
    if m.s = rs.t then binMod m.u rs.r i0 * binMod m.v rs.d j0 % 1009 else 0
  else
    if m.s < rs.t then 0
    else
      let a := binMod m.u rs.r i0 * binMod m.v rs.d j0 % 1009
      let b := (m.s.choose rs.t % 1009) *
        (powModFast (rs.y * tK % 1009) (m.s - rs.t) *
         powModFast (rs.x * tL % 1009) (n - m.s) % 1009) % 1009
      a * b % 1009

theorem specEntry_mod_eq_rowScale_mul {k l n : ℕ} (rs : RowSpec) (m : Col n)
    (hi : rs.i < k) (hj : rs.j < l) (hx : rs.x < 1009)
    (_hk : k ≤ 504) (hl : l ≤ 504) (hn : n < 65536)
    (hu : m.u < 65536) (hv : m.v < 65536) :
    (specEntry k l n rs m : ZMod 1009) =
      rowScaleSpec k l n rs *
        (scaledEntrySpecNat n (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
          (tagModNat k rs.i) (tagModNat l rs.j) rs m : ZMod 1009) := by
  unfold specEntry rowScaleSpec scaledEntrySpecNat
  by_cases h0 : rs.x = 0
  · simp only [h0, ite_true, one_mul]
    by_cases hs : m.s = rs.t
    · simp only [hs, ite_true, ZMod.natCast_mod, Nat.cast_mul,
        binMod_sound m.u rs.r (labelZ k rs.i) hu,
        binMod_sound m.v rs.d (labelZ l rs.j) hv]
      simp only [Int.cast_mul]
    · simp [hs]
  · simp only [h0, ite_false]
    by_cases ht : rs.t ≤ m.s
    · have hnt : ¬ m.s < rs.t := by omega
      have hs_le : m.s ≤ n := m.bound
      unfold intEntry
      simp only [ht, hnt, ite_true, ite_false, ZMod.natCast_mod, Nat.cast_mul,
        powModFast_sound _ _ (by omega : m.s - rs.t < 65536),
        powModFast_sound _ _ (by omega : n - m.s < 65536),
        binMod_sound m.u rs.r (labelZ k rs.i) hu,
        binMod_sound m.v rs.d (labelZ l rs.j) hv,
        tagModNat_sound]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      set q := needCentre k l ⟨rs.i, rs.j, rs.x, rs.y, rs.r, rs.d, rs.t⟩
      have hq : q = ((rs.y : ℚ) * (tagZ k rs.i : ℚ)) / ((rs.x : ℚ) * (tagZ l rs.j : ℚ)) := by
        unfold q needCentre centre
        rw [← tagZ_eq_labelWeight hi, ← tagZ_eq_labelWeight hj]
      have hden_neQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have hmulQ : (q.num : ℚ) * ((rs.x : ℚ) * (tagZ l rs.j : ℚ)) =
          ((rs.y : ℚ) * (tagZ k rs.i : ℚ)) * (q.den : ℚ) := by
        have := (Rat.num_div_den q).trans hq
        have hxQ : (rs.x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have htQ : (tagZ l rs.j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (tagZ_ne_zero hj)
        field_simp [hden_neQ, hxQ, htQ] at this
        linarith
      have hmulZ : (q.num : ZMod 1009) * ((rs.x : ZMod 1009) * (tagZ l rs.j : ZMod 1009)) =
          ((rs.y : ZMod 1009) * (tagZ k rs.i : ZMod 1009)) * (q.den : ZMod 1009) := by
        have hZ : q.num * ((rs.x : ℤ) * tagZ l rs.j) = ((rs.y : ℤ) * tagZ k rs.i) * (q.den : ℤ) := by
          exact_mod_cast hmulQ
        have := congrArg (fun z : ℤ => (z : ZMod 1009)) hZ
        simpa only [Int.cast_mul, Int.cast_natCast] using this
      set xt : ZMod 1009 := (rs.x : ZMod 1009) * (tagZ l rs.j : ZMod 1009)
      set yt : ZMod 1009 := (rs.y : ZMod 1009) * (tagZ k rs.i : ZMod 1009)
      have hxt_ne : xt ≠ 0 := mul_ne_zero (x_mod_ne_zero (Nat.pos_of_ne_zero h0) hx) (tagZ_mod_ne_zero hj hl)
      have hfrac : (q.num : ZMod 1009) = yt * (q.den : ZMod 1009) * xt⁻¹ := by
        calc (q.num : ZMod 1009) = (q.num : ZMod 1009) * xt * xt⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hxt_ne, mul_one]
          _ = yt * (q.den : ZMod 1009) * xt⁻¹ := by rw [hmulZ]
      have hadd : (m.s - rs.t) + (n - m.s) = n - rs.t := by omega
      have hinv_cancel : xt⁻¹ ^ (n - m.s) * xt ^ (n - m.s) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hxt_ne, one_pow]
      have hden_add : (q.den : ZMod 1009) ^ (m.s - rs.t) * (q.den : ZMod 1009) ^ (n - m.s) =
          (q.den : ZMod 1009) ^ (n - rs.t) := by rw [← pow_add, hadd]
      have hinv_add : xt⁻¹ ^ (m.s - rs.t) * xt⁻¹ ^ (n - m.s) = xt⁻¹ ^ (n - rs.t) := by
        rw [← pow_add, hadd]
      rw [hfrac, mul_pow, mul_pow]
      calc
        ((bin m.u rs.r (labelZ k rs.i) : ℤ) : ZMod 1009) * ((bin m.v rs.d (labelZ l rs.j) : ℤ) : ZMod 1009) *
            (m.s.choose rs.t : ZMod 1009) *
            (yt ^ (m.s - rs.t) * (q.den : ZMod 1009) ^ (m.s - rs.t) * xt⁻¹ ^ (m.s - rs.t)) *
            (q.den : ZMod 1009) ^ (n - m.s)
          = ((q.den : ZMod 1009) ^ (m.s - rs.t) * (q.den : ZMod 1009) ^ (n - m.s)) *
            (xt⁻¹ ^ (m.s - rs.t) * 1) *
            (((bin m.u rs.r (labelZ k rs.i) : ℤ) : ZMod 1009) * ((bin m.v rs.d (labelZ l rs.j) : ℤ) : ZMod 1009) *
              ((m.s.choose rs.t : ZMod 1009) * yt ^ (m.s - rs.t))) := by ring
        _ = (q.den : ZMod 1009) ^ (n - rs.t) *
            (xt⁻¹ ^ (m.s - rs.t) * (xt⁻¹ ^ (n - m.s) * xt ^ (n - m.s))) *
            (((bin m.u rs.r (labelZ k rs.i) : ℤ) : ZMod 1009) * ((bin m.v rs.d (labelZ l rs.j) : ℤ) : ZMod 1009) *
              ((m.s.choose rs.t : ZMod 1009) * yt ^ (m.s - rs.t))) := by rw [hden_add, hinv_cancel]
        _ = (q.den : ZMod 1009) ^ (n - rs.t) *
            (xt⁻¹ ^ (m.s - rs.t) * xt⁻¹ ^ (n - m.s)) *
            (((bin m.u rs.r (labelZ k rs.i) : ℤ) : ZMod 1009) * ((bin m.v rs.d (labelZ l rs.j) : ℤ) : ZMod 1009) *
              ((m.s.choose rs.t : ZMod 1009) * (yt ^ (m.s - rs.t) * xt ^ (n - m.s)))) := by ring
        _ = _ := by rw [hinv_add]
    · have hlt : m.s < rs.t := by omega
      unfold intEntry
      simp [ht, hlt]

/-! ### 4. General pivot/free bijection and row-permutation checkers -/

def checkPivotMap (N R free : ℕ) (pivL freeL invPiv : List Nat) : Bool :=
  Nat.beq pivL.length R && Nat.beq freeL.length free &&
  Nat.beq invPiv.length N && Nat.beq (R + free) N &&
  (List.range R).all (fun i =>
    let j := pivL.getD i N
    decide (j < N) && Nat.beq (invPiv.getD j N) i) &&
  (List.range free).all (fun i =>
    let j := freeL.getD i N
    decide (j < N) && Nat.beq (invPiv.getD j N) (R + i)) &&
  (List.range N).all (fun j =>
    let idx := invPiv.getD j N
    if idx < R then Nat.beq (pivL.getD idx N) j
    else Nat.beq (freeL.getD (idx - R) N) j)

def pivotEquivOfLists (N R free : ℕ) (pivL freeL invPiv : List Nat)
    (h : checkPivotMap N R free pivL freeL invPiv = true) :
    Fin R ⊕ Fin free ≃ Fin N := by
  have hb := h
  simp only [checkPivotMap, Bool.and_eq_true, Nat.beq_eq] at hb
  have hfl := hb.1.1.1.1.1.2
  have hp := hb.1.1.2
  have hf := hb.1.2
  have hinv := hb.2
  exact {
    toFun := fun x => match x with
      | Sum.inl i =>
        ⟨pivL.getD i.val N,
          of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hp i.val (List.mem_range.mpr i.isLt))).1⟩
      | Sum.inr i =>
        ⟨freeL.getD i.val N,
          of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf i.val (List.mem_range.mpr i.isLt))).1⟩
    invFun := fun j =>
      let idx := invPiv.getD j.val N
      if hlt : idx < R then Sum.inl ⟨idx, hlt⟩
      else Sum.inr ⟨idx - R, by
        have hstep := List.all_eq_true.mp hinv j.val (List.mem_range.mpr j.isLt)
        rw [ite_eq_right hlt] at hstep
        have heq := Nat.beq_eq.mp hstep
        by_contra hge
        have hge : freeL.length ≤ idx - R := by omega
        have hdef : freeL.getD (idx - R) N = N := List.getD_eq_default freeL N hge
        rw [hdef] at heq
        have hj := j.isLt
        omega⟩
    left_inv := by
      intro x
      cases x with
      | inl i =>
        have hi := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hp i.val (List.mem_range.mpr i.isLt))).2
        have hidx : invPiv.getD (pivL.getD i.val N) N = i.val := Nat.beq_eq.mp hi
        dsimp only
        have hlt : invPiv.getD (pivL.getD i.val N) N < R := by rw [hidx]; exact i.isLt
        rw [dite_eq_left hlt]; congr 1; exact Fin.ext hidx
      | inr i =>
        have hi := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf i.val (List.mem_range.mpr i.isLt))).2
        have hidx : invPiv.getD (freeL.getD i.val N) N = R + i.val := Nat.beq_eq.mp hi
        dsimp only
        have hge : ¬ (invPiv.getD (freeL.getD i.val N) N < R) := by rw [hidx]; omega
        rw [dite_eq_right hge]; congr 1; apply Fin.ext; dsimp only; omega
    right_inv := by
      intro j
      have hj := List.all_eq_true.mp hinv j.val (List.mem_range.mpr j.isLt)
      dsimp only
      by_cases hlt : invPiv.getD j.val N < R
      · rw [dite_eq_left hlt]; ext; dsimp only; rw [ite_eq_left hlt] at hj; exact Nat.beq_eq.mp hj
      · rw [dite_eq_right hlt]; ext; dsimp only; rw [ite_eq_right hlt] at hj; exact Nat.beq_eq.mp hj
  }

def checkPermMap (R : ℕ) (permL invPermL : List Nat) : Bool :=
  Nat.beq permL.length R && Nat.beq invPermL.length R &&
  (List.range R).all (fun i =>
    let j := permL.getD i R
    decide (j < R) && Nat.beq (invPermL.getD j R) i) &&
  (List.range R).all (fun j =>
    let i := invPermL.getD j R
    decide (i < R) && Nat.beq (permL.getD i R) j)

def permOfLists (R : ℕ) (permL invPermL : List Nat)
    (h : checkPermMap R permL invPermL = true) : Equiv.Perm (Fin R) := by
  have hb := h
  simp only [checkPermMap, Bool.and_eq_true, Nat.beq_eq] at hb
  have hp := hb.1.2
  have hi := hb.2
  exact {
    toFun := fun x =>
      ⟨permL.getD x.val R,
        of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hp x.val (List.mem_range.mpr x.isLt))).1⟩
    invFun := fun y =>
      ⟨invPermL.getD y.val R,
        of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hi y.val (List.mem_range.mpr y.isLt))).1⟩
    left_inv := fun x => Fin.ext (Nat.beq_eq.mp
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hp x.val (List.mem_range.mpr x.isLt))).2)
    right_inv := fun y => Fin.ext (Nat.beq_eq.mp
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hi y.val (List.mem_range.mpr y.isLt))).2)
  }

/-! ### 5. Sparse `dotSparse` and sharded Markowitz `P * S_piv = L * U` verification -/

def dotSparseAux : Nat → List (Nat × Nat) → List (Nat × Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | fuel + 1, (i, a) :: xs, (j, b) :: ys =>
    if i == j then a * b + dotSparseAux fuel xs ys
    else if i < j then dotSparseAux fuel xs ((j, b) :: ys)
    else dotSparseAux fuel ((i, a) :: xs) ys

/-- Scan a right-hand suffix until it meets or passes the left index.
The continuation handles the remaining left entries. -/
def sparseStep (recStep : List (Nat × Nat) → Nat) (i a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j,b)::ys =>
    if i == j then a * b + recStep ys
    else if i < j then recStep ((j,b)::ys)
    else sparseStep recStep i a ys

def dotSparse : List (Nat × Nat) → List (Nat × Nat) → Nat
  | [] => fun _ => 0
  | (i,a)::xs => sparseStep (dotSparse xs) i a

private theorem dotSparse_eq_aux (xs ys : List (Nat × Nat)) (n : Nat)
    (h : xs.length + ys.length ≤ n) : dotSparse xs ys = dotSparseAux n xs ys := by
  induction n generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons p xs =>
      rcases p with ⟨i, a⟩
      cases ys with
      | nil => rfl
      | cons q ys =>
        rcases q with ⟨j, b⟩
        rw [dotSparse, sparseStep, dotSparseAux]
        split
        · rw [ih xs ys (by simp only [List.length_cons] at h; omega)]
        · split
          · exact ih xs ((j,b)::ys) (by simp only [List.length_cons] at h ⊢; omega)
          · exact ih ((i,a)::xs) ys (by simp only [List.length_cons] at h ⊢; omega)

def evalSparseList (xs : List (Nat × Nat)) (k : Nat) : Nat :=
  match xs with
  | [] => 0
  | (i, a) :: rest => if i == k then a else evalSparseList rest k

def isSortedLt : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (i, _) :: (j, b) :: rest => decide (i < j) && isSortedLt ((j, b) :: rest)

private theorem isSortedLt_cons_lt {i a : Nat} {xs : List (Nat × Nat)}
    (hs : isSortedLt ((i, a) :: xs) = true) :
    ∀ p ∈ xs, i < p.1 := by
  induction xs generalizing i a with
  | nil => simp
  | cons p ps ih =>
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hs.1
    · exact Nat.lt_trans hs.1 (ih hs.2 q hq)

private theorem evalSparseList_eq_zero_of_lt {xs : List (Nat × Nat)} {k : Nat}
    (h : ∀ p ∈ xs, k < p.1) : evalSparseList xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hlt : k < p.1 := h p (by simp)
    have hne : (p.1 == k) = false := beq_false_of_ne (by omega)
    simp only [evalSparseList, hne, Bool.false_eq_true, ite_false]
    exact ih (fun q hq => h q (by simp [hq]))

private theorem evalSparseList_eq_zero_of_all_le {xs : List (Nat × Nat)} {m k : Nat}
    (h : ∀ p ∈ xs, p.1 ≤ m) (hgt : m < k) : evalSparseList xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hle : p.1 ≤ m := h p (by simp)
    have hne : (p.1 == k) = false := beq_false_of_ne (by omega)
    simp only [evalSparseList, hne, Bool.false_eq_true, ite_false]
    exact ih (fun q hq => h q (by simp [hq]))

theorem dotSparse_sound_nat (xs ys : List (Nat × Nat)) (R : ℕ)
    (hxs : isSortedLt xs = true) (hys : isSortedLt ys = true)
    (hxb : ∀ p ∈ xs, p.1 < R) (hyb : ∀ q ∈ ys, q.1 < R) :
    dotSparse xs ys = ∑ k : Fin R, evalSparseList xs k.val * evalSparseList ys k.val := by
  suffices h : ∀ (n : ℕ) (xs ys : List (Nat × Nat)),
      xs.length + ys.length ≤ n →
      isSortedLt xs = true → isSortedLt ys = true →
      (∀ p ∈ xs, p.1 < R) → (∀ q ∈ ys, q.1 < R) →
      dotSparseAux n xs ys = ∑ k : Fin R, evalSparseList xs k.val * evalSparseList ys k.val by
    rw [dotSparse_eq_aux xs ys _ le_rfl]
    exact h (xs.length + ys.length) xs ys le_rfl hxs hys hxb hyb
  intro n
  induction n with
  | zero =>
    intro xs ys hlen _ _ _ _
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy; simp [dotSparseAux, evalSparseList]
  | succ n ih =>
    intro xs ys hlen hxs hys hxb hyb
    cases xs with
    | nil => simp [dotSparseAux, evalSparseList]
    | cons p xs' =>
      cases ys with
      | nil => simp [dotSparseAux, evalSparseList]
      | cons q ys' =>
        rcases p with ⟨i, a⟩
        rcases q with ⟨j, b⟩
        have hxs'_sort : isSortedLt xs' = true := by
          cases xs' with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hxs).2
        have hys'_sort : isSortedLt ys' = true := by
          cases ys' with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hys).2
        have hxs'_b : ∀ p ∈ xs', p.1 < R := fun p hp => hxb p (by simp [hp])
        have hys'_b : ∀ q ∈ ys', q.1 < R := fun q hq => hyb q (by simp [hq])
        have hiR : i < R := hxb (i, a) (by simp)
        have hjR : j < R := hyb (j, b) (by simp)
        unfold dotSparseAux
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ite_true]
          rw [ih xs' ys' (by simp at hlen; omega) hxs'_sort hys'_sort hxs'_b hys'_b]
          have hstep : ∀ k : Fin R,
              evalSparseList ((i, a) :: xs') k.val * evalSparseList ((i, b) :: ys') k.val =
              (if k.val = i then a * b else 0) + evalSparseList xs' k.val * evalSparseList ys' k.val := by
            intro k
            by_cases hk : k.val = i
            · rw [hk, ite_eq_left rfl]
              have h1 : evalSparseList xs' i = 0 := evalSparseList_eq_zero_of_lt (isSortedLt_cons_lt hxs)
              have h2 : evalSparseList ys' i = 0 := evalSparseList_eq_zero_of_lt (isSortedLt_cons_lt hys)
              simp [evalSparseList, h1, h2]
            · rw [ite_eq_right hk, zero_add]
              have hne : (i == k.val) = false := beq_false_of_ne (by omega)
              simp [evalSparseList, hne]
          simp_rw [hstep, Finset.sum_add_distrib]
          congr 1
          have hsum_eq : (∑ k : Fin R, if k.val = i then a * b else 0) =
              ∑ k : Fin R, if k = (⟨i, hiR⟩ : Fin R) then a * b else 0 := by
            apply Finset.sum_congr rfl; intro k _
            by_cases h : k.val = i
            · have hk' : k = ⟨i, hiR⟩ := Fin.ext h; simp [hk']
            · have hk' : k ≠ ⟨i, hiR⟩ := fun he => h (congrArg Fin.val he); simp [h, hk']
          rw [hsum_eq, Finset.sum_ite_eq' Finset.univ (⟨i, hiR⟩ : Fin R) (fun _ => a * b)]
          simp
        · have hbeq : (i == j) = false := beq_false_of_ne hij
          rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
          by_cases hlt : i < j
          · simp only [hlt, ite_true]
            rw [ih xs' ((j, b) :: ys') (by simp only [List.length_cons] at hlen ⊢; omega) hxs'_sort hys hxs'_b hyb]
            apply Finset.sum_congr rfl; intro k _
            by_cases hk : k.val = i
            · rw [hk]
              have h2 : evalSparseList ((j, b) :: ys') i = 0 :=
                evalSparseList_eq_zero_of_lt (by
                  intro q hq; rcases List.mem_cons.mp hq with rfl | hq
                  · exact hlt
                  · exact Nat.lt_trans hlt (isSortedLt_cons_lt hys q hq))
              rw [h2, mul_zero, mul_zero]
            · have hne : (i == k.val) = false := beq_false_of_ne (by omega)
              simp [evalSparseList, hne]
          · have hgt : j < i := by omega
            simp only [hlt, ite_false]
            rw [ih ((i, a) :: xs') ys' (by simp only [List.length_cons] at hlen ⊢; omega) hxs hys'_sort hxb hys'_b]
            apply Finset.sum_congr rfl; intro k _
            by_cases hk : k.val = j
            · rw [hk]
              have h1 : evalSparseList ((i, a) :: xs') j = 0 :=
                evalSparseList_eq_zero_of_lt (by
                  intro p hp; rcases List.mem_cons.mp hp with rfl | hp
                  · exact hgt
                  · exact Nat.lt_trans hgt (isSortedLt_cons_lt hxs p hp))
              rw [h1, zero_mul, zero_mul]
            · have hne : (j == k.val) = false := beq_false_of_ne (by omega)
              simp [evalSparseList, hne]

def checkLRow (i : Nat) (xs : List (Nat × Nat)) : Bool :=
  isSortedLt xs &&
  xs.all (fun p => decide (p.1 ≤ i)) &&
  Nat.beq (evalSparseList xs i) 1

def checkUCol (j : Nat) (ys : List (Nat × Nat)) : Bool :=
  isSortedLt ys &&
  ys.all (fun p => decide (p.1 ≤ j)) &&
  !(Nat.beq (evalSparseList ys j % 1009) 0)

def checkLUSparseRowAux {n : ℕ} (i0 j0 tK tL : Nat) (colsL : List (Col n))
    (rs : RowSpec) (lRow : List (Nat × Nat)) :
    List Nat → List (List (Nat × Nat)) → Bool
  | [], [] => true
  | pj :: pjs, uc :: ucs =>
    let col := colsL.getD pj ⟨0, 0, 0, Nat.zero_le n⟩
    Nat.beq (dotSparse lRow uc % 1009) (scaledEntrySpecNat n i0 j0 tK tL rs col) &&
    checkLUSparseRowAux i0 j0 tK tL colsL rs lRow pjs ucs
  | _, _ => false

theorem checkLUSparseRowAux_sound {n : ℕ} (i0 j0 tK tL : Nat) (colsL : List (Col n))
    (rs : RowSpec) (lRow : List (Nat × Nat)) (pjs : List Nat) (ucs : List (List (Nat × Nat)))
    (h : checkLUSparseRowAux i0 j0 tK tL colsL rs lRow pjs ucs = true)
    (j : Nat) (hj : j < pjs.length) :
    dotSparse lRow (ucs.getD j []) % 1009 =
      scaledEntrySpecNat n i0 j0 tK tL rs (colsL.getD (pjs.getD j 0) ⟨0, 0, 0, Nat.zero_le n⟩) := by
  induction pjs generalizing ucs j with
  | nil => simp at hj
  | cons pj pjs ih =>
    cases ucs with
    | nil => simp [checkLUSparseRowAux] at h
    | cons uc ucs =>
      simp only [checkLUSparseRowAux, Bool.and_eq_true, Nat.beq_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j => exact ih ucs h.2 j (by simpa using hj)

theorem pivot_nonzero_of_sparse_lu {N R free : ℕ}
    (U_mat : Matrix (Fin R) (Fin N) ℤ)
    (pivot : Fin R ⊕ Fin free ≃ Fin N)
    (c : Fin R → ZMod 1009) (hc : ∀ r, c r ≠ 0)
    (S : Matrix (Fin R) (Fin N) (ZMod 1009))
    (hS : ∀ r j, (U_mat r j : ZMod 1009) = c r * S r j)
    (rperm : Equiv.Perm (Fin R))
    (lRows uCols : List (List (Nat × Nat)))
    (hLchk : ∀ i : Fin R, checkLRow i.val (lRows.getD i.val []) = true)
    (hUchk : ∀ j : Fin R, checkUCol j.val (uCols.getD j.val []) = true)
    (hLU : ∀ i j : Fin R,
      (dotSparse (lRows.getD i.val []) (uCols.getD j.val []) : ZMod 1009) =
        S (rperm i) (pivot (Sum.inl j))) :
    ((pivotBlock U_mat pivot).det : ZMod 1009) ≠ 0 := by
  let L : Matrix (Fin R) (Fin R) (ZMod 1009) :=
    fun i k => (evalSparseList (lRows.getD i.val []) k.val : ZMod 1009)
  let U : Matrix (Fin R) (Fin R) (ZMod 1009) :=
    fun k j => (evalSparseList (uCols.getD j.val []) k.val : ZMod 1009)
  have hLtri : L.IsLowerTriangular := by
    intro i k hlt
    have hgt : i.val < k.val := hlt
    have hcL := hLchk i
    simp only [checkLRow, Bool.and_eq_true] at hcL
    change (evalSparseList (lRows.getD i.val []) k.val : ZMod 1009) = 0
    rw [evalSparseList_eq_zero_of_all_le
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp hcL.1.2 p hp)) hgt, Nat.cast_zero]
  have hUtri : U.IsUpperTriangular := by
    intro k j hlt
    have hgt : j.val < k.val := hlt
    have hcU := hUchk j
    simp only [checkUCol, Bool.and_eq_true] at hcU
    change (evalSparseList (uCols.getD j.val []) k.val : ZMod 1009) = 0
    rw [evalSparseList_eq_zero_of_all_le
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp hcU.1.2 p hp)) hgt, Nat.cast_zero]
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    apply Finset.prod_eq_one
    intro i _
    have hcL := hLchk i
    simp only [checkLRow, Bool.and_eq_true, Nat.beq_eq] at hcL
    change (evalSparseList (lRows.getD i.val []) i.val : ZMod 1009) = 1
    rw [hcL.2, Nat.cast_one]
  have hUdet : U.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hUtri]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hcU := hUchk j
    simp only [checkUCol, Bool.and_eq_true, Bool.not_eq_true'] at hcU
    change (evalSparseList (uCols.getD j.val []) j.val : ZMod 1009) ≠ 0
    intro hz
    have hval : (evalSparseList (uCols.getD j.val []) j.val : ZMod 1009).val = 0 := by rw [hz]; rfl
    rw [ZMod.val_natCast] at hval
    have hbt := Nat.beq_eq.mpr hval
    have hcU2 := hcU.2
    rw [hbt] at hcU2
    exact Bool.noConfusion hcU2
  have hmat : S.submatrix rperm (fun j => pivot (Sum.inl j)) = L * U := by
    ext i j
    have hcL := hLchk i
    have hcU := hUchk j
    simp only [checkLRow, Bool.and_eq_true] at hcL
    simp only [checkUCol, Bool.and_eq_true] at hcU
    have hds := dotSparse_sound_nat (lRows.getD i.val []) (uCols.getD j.val []) R
      hcL.1.1 hcU.1.1
      (fun p hp => by have := of_decide_eq_true (List.all_eq_true.mp hcL.1.2 p hp); omega)
      (fun q hq => by have := of_decide_eq_true (List.all_eq_true.mp hcU.1.2 q hq); omega)
    have hcast := congrArg (fun m : ℕ => (m : ZMod 1009)) hds
    rw [Nat.cast_sum] at hcast
    simp only [Nat.cast_mul] at hcast
    exact (hLU i j).symm.trans hcast
  have hSpiv_ne : (S.submatrix id (fun j => pivot (Sum.inl j))).det ≠ 0 := by
    have hperm_det : (S.submatrix rperm (fun j => pivot (Sum.inl j))).det =
        (Equiv.Perm.sign rperm : ZMod 1009) * (S.submatrix id (fun j => pivot (Sum.inl j))).det :=
      Matrix.det_permute rperm (S.submatrix id (fun j => pivot (Sum.inl j)))
    have hlud : (L * U).det ≠ 0 := by
      rw [Matrix.det_mul, hLdet, one_mul]; exact hUdet
    rw [hmat] at hperm_det
    intro hz
    rw [hz, mul_zero] at hperm_det
    exact hlud hperm_det
  have hdet_eq : reduceMat 1009 (pivotBlock U_mat pivot) =
      Matrix.diagonal c * S.submatrix id (fun j => pivot (Sum.inl j)) := by
    ext r j
    simp only [reduceMat, pivotBlock, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_mul, Int.coe_castRingHom]
    exact hS r (pivot (Sum.inl j))
  rw [reduceMat_det, hdet_eq, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun r _ => hc r)) hSpiv_ne

/-! ### 6. Direct kernel checker without storing full `scaledRows` -/

def dotSpecRow {n : ℕ} (i0 j0 tK tL : Nat) (rs : RowSpec) :
    List (Col n) → List Nat → Nat
  | c :: cs, z :: zs =>
    if Nat.beq z 0 then dotSpecRow i0 j0 tK tL rs cs zs
    else
      let v := scaledEntrySpecNat n i0 j0 tK tL rs c
      if Nat.beq v 0 then dotSpecRow i0 j0 tK tL rs cs zs
      else v * z + dotSpecRow i0 j0 tK tL rs cs zs
  | _, _ => 0

theorem dotSpecRow_sound {n N : ℕ} (i0 j0 tK tL : Nat) (rs : RowSpec)
    (cs : List (Col n)) (zs : List Nat) (hc : cs.length = N) (hz : zs.length = N) :
    (dotSpecRow i0 j0 tK tL rs cs zs : ZMod 1009) =
      ∑ j : Fin N,
        (scaledEntrySpecNat n i0 j0 tK tL rs (cs.getD j.val ⟨0, 0, 0, Nat.zero_le n⟩) : ZMod 1009) *
        (zs.getD j.val 0 : ZMod 1009) := by
  induction N generalizing cs zs with
  | zero =>
    cases cs with
    | nil => cases zs with | nil => simp [dotSpecRow] | cons _ _ => simp at hz
    | cons _ _ => simp at hc
  | succ N ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      cases zs with
      | nil => simp at hz
      | cons z zs =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [← ih cs zs (by simpa using hc) (by simpa using hz)]
        by_cases hz0 : z = 0
        · subst hz0
          change ((if (Nat.beq 0 0) = true then dotSpecRow i0 j0 tK tL rs cs zs
            else if (Nat.beq (scaledEntrySpecNat n i0 j0 tK tL rs c) 0) = true then dotSpecRow i0 j0 tK tL rs cs zs
            else scaledEntrySpecNat n i0 j0 tK tL rs c * 0 + dotSpecRow i0 j0 tK tL rs cs zs : Nat) : ZMod 1009) = _
          simp
        · have hzb : (Nat.beq z 0) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hz0
          change ((if (Nat.beq z 0) = true then dotSpecRow i0 j0 tK tL rs cs zs
            else if (Nat.beq (scaledEntrySpecNat n i0 j0 tK tL rs c) 0) = true then dotSpecRow i0 j0 tK tL rs cs zs
            else scaledEntrySpecNat n i0 j0 tK tL rs c * z + dotSpecRow i0 j0 tK tL rs cs zs : Nat) : ZMod 1009) = _
          rw [hzb]; simp only [Bool.false_eq_true, ite_false]
          by_cases hv0 : scaledEntrySpecNat n i0 j0 tK tL rs c = 0
          · simp [hv0]
          · have hvb : (Nat.beq (scaledEntrySpecNat n i0 j0 tK tL rs c) 0) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hv0
            rw [hvb]; simp only [Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_mul]

def checkKernelSpecChunk {n : ℕ} (k l : ℕ) (colsL : List (Col n))
    (zList : List Nat) (specs : List RowSpec) : Bool :=
  specs.all fun rs =>
    Nat.beq (dotSpecRow (intMod1009 (labelZ k rs.i)) (intMod1009 (labelZ l rs.j))
      (tagModNat k rs.i) (tagModNat l rs.j) rs colsL zList % 1009) 0

theorem kernel_of_checkKernelSpec {n N R : ℕ} (k l : ℕ)
    (colsL : List (Col n)) (hclen : colsL.length = N)
    (U_mat : Matrix (Fin R) (Fin N) ℤ)
    (c : Fin R → ZMod 1009)
    (repSpec : Fin R → RowSpec)
    (hS : ∀ (i : Fin R) (j : Fin N),
      (U_mat i j : ZMod 1009) =
        c i * (scaledEntrySpecNat n (intMod1009 (labelZ k (repSpec i).i))
          (intMod1009 (labelZ l (repSpec i).j))
          (tagModNat k (repSpec i).i) (tagModNat l (repSpec i).j)
          (repSpec i) (colsL.getD j.val ⟨0, 0, 0, Nat.zero_le n⟩) : ZMod 1009))
    (zList : List Nat) (hzlen : zList.length = N)
    (hchk : ∀ i : Fin R,
      dotSpecRow (intMod1009 (labelZ k (repSpec i).i)) (intMod1009 (labelZ l (repSpec i).j))
        (tagModNat k (repSpec i).i) (tagModNat l (repSpec i).j)
        (repSpec i) colsL zList % 1009 = 0) :
    reduceMat 1009 U_mat *ᵥ (fun j : Fin N => (zList.getD j.val 0 : ZMod 1009)) = 0 := by
  let S : Matrix (Fin R) (Fin N) (ZMod 1009) := fun i j =>
    (scaledEntrySpecNat n (intMod1009 (labelZ k (repSpec i).i))
      (intMod1009 (labelZ l (repSpec i).j))
      (tagModNat k (repSpec i).i) (tagModNat l (repSpec i).j)
      (repSpec i) (colsL.getD j.val ⟨0, 0, 0, Nat.zero_le n⟩) : ZMod 1009)
  apply kernel_of_scaled U_mat c S hS
  funext i
  have hmod : (dotSpecRow (intMod1009 (labelZ k (repSpec i).i))
      (intMod1009 (labelZ l (repSpec i).j))
      (tagModNat k (repSpec i).i) (tagModNat l (repSpec i).j)
      (repSpec i) colsL zList : ZMod 1009) = 0 := by
    rw [← ZMod.natCast_mod, hchk i, Nat.cast_zero]
  rw [dotSpecRow_sound _ _ _ _ _ colsL zList hclen hzlen] at hmod
  exact hmod

/-! ### 7. Polymorphic `Col n` top-column extraction and Horner evaluation -/

def checkTopListN {n : ℕ} (k l d : ℕ) (W : ℤ) (cols : List (Col n)) (idx : Nat) : List Nat → Bool
  | top =>
    match cols with
    | [] => top.isEmpty
    | c :: cs =>
      if columnWeight k l d c.u c.v c.s == W then
        match top with
        | t :: ts => Nat.beq idx t && checkTopListN k l d W cs (idx + 1) ts
        | [] => false
      else
        checkTopListN k l d W cs (idx + 1) top

theorem checkTopListN_sound {n : ℕ} (k l d : ℕ) (W : ℤ) (cols : List (Col n)) (idx : Nat) (top : List Nat)
    (h : checkTopListN k l d W cols idx top = true) :
    top.Nodup ∧
    (∀ t ∈ top, idx ≤ t ∧ t < idx + cols.length) ∧
    (∀ j < cols.length,
      (columnWeight k l d (cols.getD j ⟨0, 0, 0, Nat.zero_le n⟩).u
        (cols.getD j ⟨0, 0, 0, Nat.zero_le n⟩).v
        (cols.getD j ⟨0, 0, 0, Nat.zero_le n⟩).s = W) ↔ idx + j ∈ top) := by
  induction cols generalizing idx top with
  | nil =>
    cases top with
    | nil => simp
    | cons t ts => simp [checkTopListN] at h
  | cons c cs ih =>
    unfold checkTopListN at h
    by_cases hw : columnWeight k l d c.u c.v c.s = W
    · simp only [hw, beq_self_eq_true, ite_true] at h
      cases top with
      | nil => simp at h
      | cons t ts =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨hnd, hbd, hiff⟩ := ih (idx + 1) ts hrest
        refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := (hbd idx hm).1; omega, hnd⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨le_rfl, by simp⟩
          · have := hbd x hx; exact ⟨by omega, by simp; omega⟩
        · intro j hj
          cases j with
          | zero => simp [hw]
          | succ j =>
            have hj' : j < cs.length := by simpa using hj
            have hi := hiff j hj'
            simp only [List.getD_cons_succ, List.mem_cons]
            constructor
            · intro hw'; right; rw [show idx + (j + 1) = idx + 1 + j by omega]; exact hi.mp hw'
            · rintro (he | hm)
              · omega
              · exact hi.mpr (by rwa [show idx + 1 + j = idx + (j + 1) by omega])
    · have hwf : (columnWeight k l d c.u c.v c.s == W) = false := beq_false_of_ne hw
      dsimp only at h
      rw [hwf] at h
      change checkTopListN k l d W cs (idx + 1) top = true at h
      obtain ⟨hnd, hbd, hiff⟩ := ih (idx + 1) top h
      refine ⟨hnd, ?_, ?_⟩
      · intro x hx; have := hbd x hx; exact ⟨by omega, by simp only [List.length_cons]; omega⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getD_cons_zero, add_zero]
          constructor
          · intro hc; exact absurd hc hw
          · intro hm; have := (hbd idx hm).1; omega
        | succ j =>
          have hj' : j < cs.length := by simpa using hj
          have hi := hiff j hj'
          simp only [List.getD_cons_succ]
          rw [show idx + (j + 1) = idx + 1 + j by omega]
          exact hi

def checkWeightLeN {n : ℕ} (k l d : ℕ) (W : ℤ) (cols : List (Col n)) : Bool :=
  cols.all fun c => decide (IntegerTiedLeading.integerWeight k l d c ≤ W)

theorem checkWeightLeN_sound {n N : ℕ} (k l d : ℕ) (W : ℤ) (colsL : List (Col n))
    (hlen : colsL.length = N) (h : checkWeightLeN k l d W colsL = true) :
    ∀ i : Fin N, IntegerTiedLeading.integerWeight k l d (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩) ≤ W := by
  intro i
  have hmem : colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩ ∈ colsL := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

def checkExpBoundsN {n : ℕ} (l : ℕ) (lo hi : ℤ) (colsL : List (Col n)) (top : List Nat) : Bool :=
  top.all fun i =>
    let c := colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩
    let h := lateExponent l c.v c.s
    decide (lo ≤ h ∧ h ≤ hi)

theorem checkExpBoundsN_sound {n N : ℕ} (l : ℕ) (lo hi : ℤ) (colsL : List (Col n))
    (top : List Nat) (h : checkExpBoundsN l lo hi colsL top = true)
    (topS : Finset (Fin N)) (htop : ∀ i : Fin N, i ∈ topS ↔ i.val ∈ top) :
    ∀ i ∈ topS,
      lo ≤ lateExponent l (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩).v
          (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩).s ∧
      lateExponent l (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩).v
          (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le n⟩).s ≤ hi := by
  intro i hiS
  exact of_decide_eq_true (List.all_eq_true.mp h i.val ((htop i).mp hiS))

def topAccumN {n : ℕ} (l d : ℕ) (colsL : List (Col n)) (lo : ℤ) (zList : List Nat)
    (top : List Nat) (cs : List Nat) : List Nat :=
  match top with
  | [] => cs
  | i :: is =>
    let col := colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩
    let w := zList.getD i 0 * powMod1009 (d % 1009) col.s % 1009
    let idx := (lateExponent l col.v col.s - lo).toNat
    topAccumN l d colsL lo zList is (addAtMod cs idx w)

private theorem addAtMod_len (xs : List Nat) (idx w : Nat) :
    (addAtMod xs idx w).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih => cases idx <;> simp [addAtMod, ih]

theorem evalHomogFrom_topAccumN {n : ℕ} (l d : ℕ) (colsL : List (Col n)) (lo hi : ℤ)
    (zList : List Nat) (top : List Nat) (cs : List Nat) (a b : ZMod 1009)
    (hbd : ∀ i ∈ top,
      let col := colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩
      (lateExponent l col.v col.s - lo).toNat < cs.length ∧
      lo ≤ lateExponent l col.v col.s ∧ lateExponent l col.v col.s ≤ hi)
    (hd : cs.length = (hi - lo).toNat + 1) :
    evalHomogFrom (topAccumN l d colsL lo zList top cs) 0 (hi - lo).toNat a b =
      evalHomogFrom cs 0 (hi - lo).toNat a b +
        (top.map fun i =>
          let col := colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩
          let h := lateExponent l col.v col.s
          (zList.getD i 0 : ZMod 1009) * (d : ZMod 1009) ^ col.s *
            a ^ (h - lo).toNat * b ^ (hi - h).toNat).sum := by
  induction top generalizing cs with
  | nil => simp [topAccumN]
  | cons i is ih =>
    have ⟨hidx, hlo, hhi⟩ := hbd i (by simp)
    have hrest : ∀ j ∈ is,
        let col := colsL.getD j ⟨0, 0, 0, Nat.zero_le n⟩
        (lateExponent l col.v col.s - lo).toNat <
          (addAtMod cs ((lateExponent l (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).v
            (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s - lo).toNat)
            (zList.getD i 0 * powMod1009 (d % 1009) (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s % 1009)).length ∧
        lo ≤ lateExponent l col.v col.s ∧ lateExponent l col.v col.s ≤ hi := by
      intro j hj
      simpa [addAtMod_len] using hbd j (by simp [hj])
    have hd' : (addAtMod cs ((lateExponent l (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).v
        (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s - lo).toNat)
        (zList.getD i 0 * powMod1009 (d % 1009) (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s % 1009)).length =
      (hi - lo).toNat + 1 := by
      simpa [addAtMod_len] using hd
    unfold topAccumN
    rw [ih _ hrest hd', evalHomogFrom_addAtMod _ _ _ _ _ _ _ hidx]
    simp only [List.map_cons, List.sum_cons, zero_add, ZMod.natCast_mod, Nat.cast_mul,
      powMod1009_sound]
    have hsub : (hi - lo).toNat - (lateExponent l (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).v
        (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s - lo).toNat =
      (hi - lateExponent l (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).v
        (colsL.getD i ⟨0, 0, 0, Nat.zero_le n⟩).s).toNat := by omega
    rw [hsub]
    ring

theorem value_eq_evalHomogN {k l d : ℕ}
    (sys : MonomialSystem k l d 1009)
    (colsL : List (Col sys.n))
    (top : List Nat) (hnd : top.Nodup) (hlt : ∀ i ∈ top, i < sys.N)
    (htopS : sys.top = (top.pmap (fun i hi => (⟨i, hi⟩ : Fin sys.N)) hlt).toFinset)
    (hcols : ∀ i : Fin sys.N,
      (sys.cols i).v = (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le sys.n⟩).v ∧
      (sys.cols i).s = (colsL.getD i.val ⟨0, 0, 0, Nat.zero_le sys.n⟩).s)
    (zList : List Nat)
    (poly : List Nat)
    (hpoly : topAccumN l d colsL sys.lo zList top (List.replicate ((sys.hi - sys.lo).toNat + 1) 0) = poly)
    (a b : ZMod 1009) :
    sys.value (fun i : Fin sys.N => (zList.getD i.val 0 : ZMod 1009)) a b =
      evalHomogFrom poly 0 (sys.hi - sys.lo).toNat a b := by
  have hbd : ∀ i ∈ top,
      let col := colsL.getD i ⟨0, 0, 0, Nat.zero_le sys.n⟩
      (lateExponent l col.v col.s - sys.lo).toNat < (List.replicate ((sys.hi - sys.lo).toNat + 1) 0).length ∧
      sys.lo ≤ lateExponent l col.v col.s ∧ lateExponent l col.v col.s ≤ sys.hi := by
    intro i hi
    have hmem : (⟨i, hlt i hi⟩ : Fin sys.N) ∈ sys.top := by
      rw [htopS, List.mem_toFinset]
      exact List.mem_pmap.mpr ⟨i, hi, rfl⟩
    have ⟨h1, h2⟩ := sys.exponent_bounds ⟨i, hlt i hi⟩ hmem
    have ⟨hv, hs⟩ := hcols ⟨i, hlt i hi⟩
    rw [hv, hs] at h1 h2
    simp only [List.length_replicate]
    dsimp only at h1 h2 ⊢
    exact ⟨by omega, h1, h2⟩
  rw [← hpoly, evalHomogFrom_topAccumN l d colsL sys.lo sys.hi zList top _ a b hbd (List.length_replicate)]
  rw [evalHomogFrom_replicate_zero, zero_add]
  unfold MonomialSystem.value homogeneousTopLinear
  rw [htopS]
  have hnd' : (top.pmap (fun i hi => (⟨i, hi⟩ : Fin sys.N)) hlt).Nodup :=
    List.Nodup.pmap (by intro a _ b _ h; exact congrArg Fin.val h) hnd
  rw [List.sum_toFinset _ hnd', List.map_pmap]
  congr 1
  clear hnd hnd' htopS hbd hpoly
  induction top with
  | nil => rfl
  | cons i is ih =>
    simp only [List.pmap_cons, List.map_cons]
    have ⟨hv, hs⟩ := hcols ⟨i, hlt i (by simp)⟩
    have hi_eq := ih (fun j hj => hlt j (by simp [hj]))
    rw [hi_eq]
    simp only [hv, hs]

end
end Conjectures.Erdos.P931.IntegerMultiChecks

#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.specEntry_reflect_i
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.specEntry_reflect_j
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.intEntry_eq_collapsed_sum
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.homogeneousCoverCheck_of_spec
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.rowScaleSpec_ne_zero
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.specEntry_mod_eq_rowScale_mul
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.pivotEquivOfLists
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.permOfLists
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.dotSparse_sound_nat
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.pivot_nonzero_of_sparse_lu
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.kernel_of_checkKernelSpec
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.checkTopListN_sound
#print axioms Conjectures.Erdos.P931.IntegerMultiChecks.value_eq_evalHomogN
