module
public import Erdos931.Integer.Ordinary.IntegerOrdinarySmallChecks

@[expose] public section

/-!
# Fast structural and chunked kernel checks for template (n,A,B,ep,cp)=(3,1,1,0,0)

This module keeps all frozen definitions, `MonomialSystem`, exact `Need`
coverage, semantic bridges, and `no_centered` signatures unchanged. It only
accelerates certificate verification in Lean's default kernel by:
1. Proving exact `(i, j)` reflection symmetry of `intEntry` for `(3,1,1,0,0)`,
   avoiding repeated rational GCD / `intEntry` evaluation in `homogeneousCoverCheck`.
2. Factoring `reduceMat 1009 rowMatrix` as `diag(rowScale) * scaledMat` where
   every `rowScale r` is a proved nonzero unit in `ZMod 1009`, eliminating all
   70+ digit integer reductions during inverse and kernel checks.
3. Checking matrix inverses, kernel equations, top-column extraction, and
   Horner polynomial coverage via pure `Nat` structural recursion with zero
   short-circuiting and bounded row chunks.

Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used;
no `sorry`, no `native_decide`, and no `maxRecDepth` / `maxHeartbeats` increase.
-/
namespace Conjectures.Erdos.P931.IntegerFastChecks
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-! ### 1. Exact characterization of `needs k l 3 1 1` and reflection symmetry -/

theorem mem_needs_311 {k l : ℕ} {a : Need} (ha : a ∈ needs k l 3 1 1) :
    a.i < k ∧ a.j < l ∧ a.x = 1 ∧ a.y = 1 ∧ a.r = 0 ∧ a.d = 0 ∧ a.t = 0 := by
  unfold needs at ha
  obtain ⟨x, hxR, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨y, hyR, ha⟩ := List.mem_flatMap.mp ha
  by_cases hxy : 0 < x ∧ 0 < y ∧ x.Coprime y
  · rw [ite_eq_left hxy] at ha
    obtain ⟨r, hrR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, hdR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, htR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hiR, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp ha
    have hi := List.mem_range.mp hiR
    have hj := List.mem_range.mp hjR
    have hr := List.mem_range.mp hrR
    have hd := List.mem_range.mp hdR
    have ht := List.mem_range.mp htR
    have hxpos : 1 ≤ x := hxy.1
    have hypos : 1 ≤ y := hxy.2.1
    have hrx : r ≤ r * x := Nat.le_mul_of_pos_right r hxy.1
    have hdy : d ≤ d * y := Nat.le_mul_of_pos_right d hxy.2.1
    have h1 : (1 + r) * x + 1 * y < 3 := by
      have : (1 + r) * x + 1 * y = x + r * x + y := by ring
      omega
    have h2 : x + y < 3 := by
      have : (1 + r) * x + 1 * y = x + r * x + y := by ring
      omega
    have hx1 : x = 1 := by omega
    have hy1 : y = 1 := by omega
    subst hx1 hy1
    dsimp only
    exact ⟨hi, hj, rfl, rfl, by omega, by omega, by omega⟩
  · rw [ite_eq_right hxy] at ha
    simp at ha

def tagZ (k i : ℕ) : ℤ :=
  ∏ j ∈ (Finset.range k).erase i, (labelZ k i - labelZ k j)

theorem labelZ_reflect {k i : ℕ} (hi : i < k) :
    labelZ k (k - 1 - i) = -labelZ k i := by
  unfold labelZ
  omega

theorem labelQ_eq_cast (k i : ℕ) : labelQ k i = (labelZ k i : ℚ) := (labelCast k i).symm

theorem labelZ_injective (k : ℕ) : Function.Injective (labelZ k) := by
  intro i j h
  unfold labelZ at h
  omega

theorem tagZ_eq_labelWeight {k i : ℕ} (hi : i < k) :
    (tagZ k i : ℚ) = labelWeight (centeredLabels k) (labelQ k i) := by
  unfold tagZ labelWeight centeredLabels
  rw [Int.cast_prod]
  have he : ((Finset.range k).image (fun j : ℕ => 2 * (j : ℚ) + 1 - (k : ℚ))).erase (labelQ k i) =
      ((Finset.range k).erase i).image (fun j : ℕ => labelQ k j) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      refine ⟨j, ⟨?_, hj⟩, rfl⟩
      intro hji; subst hji; exact hne rfl
    · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
      refine ⟨?_, j, hj, rfl⟩
      intro heq
      apply hji
      have : (labelZ k j : ℚ) = (labelZ k i : ℚ) := by simpa only [labelCast] using heq
      exact labelZ_injective k (Int.cast_injective this)
  rw [he, Finset.prod_image (by
    intro a _ b _ hab
    have : (labelZ k a : ℚ) = (labelZ k b : ℚ) := by
      simpa only [labelCast] using hab
    exact labelZ_injective k (Int.cast_injective this))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Int.cast_sub, labelCast]

theorem tagZ_reflect {k i : ℕ} (hi : i < k) :
    tagZ k (k - 1 - i) = (-1 : ℤ) ^ (k - 1) * tagZ k i := by
  unfold tagZ
  have hbij :
      ∏ j ∈ (Finset.range k).erase (k - 1 - i), (labelZ k (k - 1 - i) - labelZ k j) =
      ∏ j ∈ (Finset.range k).erase i, (labelZ k (k - 1 - i) - labelZ k (k - 1 - j)) := by
    refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      have ⟨hne, hlt⟩ := Finset.mem_erase.mp hj
      have hlt' := Finset.mem_range.mp hlt
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
      have hb' := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
      omega
    · intro b hb
      have ⟨hne, hlt⟩ := Finset.mem_erase.mp hb
      have hlt' := Finset.mem_range.mp hlt
      exact ⟨k - 1 - b, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      rw [show k - 1 - (k - 1 - j) = j by omega]
  rw [hbij]
  have hneg : ∀ j ∈ (Finset.range k).erase i,
      labelZ k (k - 1 - i) - labelZ k (k - 1 - j) = (-1 : ℤ) * (labelZ k i - labelZ k j) := by
    intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    rw [labelZ_reflect hi, labelZ_reflect hj']
    ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : ((Finset.range k).erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
  rw [hcard]

theorem tagZ_mod_ne_zero {k i : ℕ} (_hi : i < k) (hk : k ≤ 504) :
    (tagZ k i : ZMod 1009) ≠ 0 := by
  unfold tagZ
  rw [Int.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have ⟨hji, hjlt⟩ := Finset.mem_erase.mp hj
  have hj' := Finset.mem_range.mp hjlt
  intro hz
  have hdvd : (1009 : ℤ) ∣ (labelZ k i - labelZ k j) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1009).mp hz
  have hdiff : labelZ k i - labelZ k j = 2 * ((i : ℤ) - (j : ℤ)) := by
    unfold labelZ; ring
  rw [hdiff] at hdvd
  have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
  have hbd : |(2 * ((i : ℤ) - (j : ℤ)))| < 1009 := by
    rw [abs_lt]; constructor <;> omega
  have hzero : 2 * ((i : ℤ) - (j : ℤ)) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd hbd
  omega

theorem tagZ_ne_zero {k i : ℕ} (_hi : i < k) : tagZ k i ≠ 0 := by
  unfold tagZ
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  intro hz
  exact hji (labelZ_injective k (sub_eq_zero.mp hz)).symm

theorem needCentre_311 {k l i j : ℕ} (hi : i < k) (hj : j < l) :
    needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩ = (tagZ k i : ℚ) / (tagZ l j : ℚ) := by
  unfold needCentre centre
  simp only [Nat.cast_one, one_mul]
  rw [tagZ_eq_labelWeight hi, tagZ_eq_labelWeight hj]

theorem needCentre_den_mod_ne_zero {k l i j : ℕ}
    (hi : i < k) (hj : j < l) (_hk : k ≤ 504) (hl : l ≤ 504) :
    ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ZMod 1009) ≠ 0 := by
  let q := needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩
  have hq : q = (tagZ k i : ℚ) / (tagZ l j : ℚ) := needCentre_311 hi hj
  have htL_ne : (tagZ l j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (tagZ_ne_zero hj)
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hmulQ : (q.num : ℚ) * (tagZ l j : ℚ) = (tagZ k i : ℚ) * (q.den : ℚ) := by
    have := (Rat.num_div_den q).trans hq
    field_simp [hqden_ne, htL_ne] at this
    linarith
  have hmulZ : q.num * tagZ l j = tagZ k i * (q.den : ℤ) := by
    exact_mod_cast hmulQ
  have hmod := congrArg (fun z : ℤ => (z : ZMod 1009)) hmulZ
  intro hdz
  simp only [Int.cast_mul, Int.cast_natCast] at hmod
  rw [hdz, mul_zero] at hmod
  have hnum_zero : (q.num : ZMod 1009) = 0 :=
    (mul_eq_zero.mp hmod).resolve_right (tagZ_mod_ne_zero hj hl)
  have hpair := reduced_pair_mod_nonzero q 1009
  rcases hpair with h | h
  · exact h hnum_zero
  · exact h hdz

private theorem intEntry_311_eq {k l i j : ℕ} (m : Col 3) :
    intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ m =
      (labelZ k i) ^ m.u * (labelZ l j) ^ m.v *
        (needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num ^ m.s *
        ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ℤ) ^ (3 - m.s) := by
  unfold intEntry bin
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, Nat.sub_zero]

private theorem neg_one_pow_of_even {e : ℕ} (h : e % 2 = 0) : (-1 : ℤ) ^ e = 1 := by
  have he : Even e := Nat.even_iff.mpr h
  exact he.neg_one_pow

theorem intEntry_reflect_i {k l i j : ℕ} (hi : i < k) (hj : j < l) (m : Col 3)
    (hpar : (m.u + (k - 1) * m.s) % 2 = 0) :
    intEntry k l ⟨k - 1 - i, j, 1, 1, 0, 0, 0⟩ m = intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ m := by
  have hri : k - 1 - i < k := by omega
  have hz : needCentre k l ⟨k - 1 - i, j, 1, 1, 0, 0, 0⟩ =
      (-1 : ℚ) ^ (k - 1) * needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩ := by
    rw [needCentre_311 hri hj, needCentre_311 hi hj, tagZ_reflect hi]
    push_cast
    ring
  rw [intEntry_311_eq, intEntry_311_eq, labelZ_reflect hi, hz]
  rcases Nat.even_or_odd (k - 1) with he | ho
  · rw [he.neg_one_pow, one_mul]
    have hu : m.u % 2 = 0 := by
      have hk2 : (k - 1) % 2 = 0 := Nat.even_iff.mp he
      have : ((k - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hk2, zero_mul, Nat.zero_mod]
      omega
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_of_even hu, one_mul]
  · rw [ho.neg_one_pow, neg_one_mul, Rat.neg_num, Rat.neg_den]
    have hus : (m.u + m.s) % 2 = 0 := by
      have hk2 : (k - 1) % 2 = 1 := Nat.odd_iff.mp ho
      have : ((k - 1) * m.s) % 2 = m.s % 2 := by rw [Nat.mul_mod, hk2, one_mul, Nat.mod_mod]
      omega
    calc
      (-labelZ k i) ^ m.u * labelZ l j ^ m.v *
          (-(needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num) ^ m.s *
          ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ℤ) ^ (3 - m.s)
        = (-1 : ℤ) ^ (m.u + m.s) *
          (labelZ k i ^ m.u * labelZ l j ^ m.v *
            (needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num ^ m.s *
            ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ℤ) ^ (3 - m.s)) := by
          rw [neg_eq_neg_one_mul (labelZ k i), neg_eq_neg_one_mul (needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num,
            mul_pow, mul_pow, pow_add]
          ring
      _ = _ := by rw [neg_one_pow_of_even hus, one_mul]

theorem intEntry_reflect_j {k l i j : ℕ} (hi : i < k) (hj : j < l) (m : Col 3)
    (hpar : (m.v + (l - 1) * m.s) % 2 = 0) :
    intEntry k l ⟨i, l - 1 - j, 1, 1, 0, 0, 0⟩ m = intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ m := by
  have hrj : l - 1 - j < l := by omega
  have htL_ne : (tagZ l j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (tagZ_ne_zero hj)
  have hz : needCentre k l ⟨i, l - 1 - j, 1, 1, 0, 0, 0⟩ =
      (-1 : ℚ) ^ (l - 1) * needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩ := by
    rw [needCentre_311 hi hrj, needCentre_311 hi hj, tagZ_reflect hj]
    rcases Nat.even_or_odd (l - 1) with he | ho
    · rw [he.neg_one_pow]; push_cast; simp [he.neg_one_pow]
    · rw [ho.neg_one_pow]; push_cast; simp [ho.neg_one_pow, div_neg]
  rw [intEntry_311_eq, intEntry_311_eq, labelZ_reflect hj, hz]
  rcases Nat.even_or_odd (l - 1) with he | ho
  · rw [he.neg_one_pow, one_mul]
    have hv : m.v % 2 = 0 := by
      have hl2 : (l - 1) % 2 = 0 := Nat.even_iff.mp he
      have : ((l - 1) * m.s) % 2 = 0 := by rw [Nat.mul_mod, hl2, zero_mul, Nat.zero_mod]
      omega
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_of_even hv, one_mul]
  · rw [ho.neg_one_pow, neg_one_mul, Rat.neg_num, Rat.neg_den]
    have hvs : (m.v + m.s) % 2 = 0 := by
      have hl2 : (l - 1) % 2 = 1 := Nat.odd_iff.mp ho
      have : ((l - 1) * m.s) % 2 = m.s % 2 := by rw [Nat.mul_mod, hl2, one_mul, Nat.mod_mod]
      omega
    calc
      labelZ k i ^ m.u * (-labelZ l j) ^ m.v *
          (-(needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num) ^ m.s *
          ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ℤ) ^ (3 - m.s)
        = (-1 : ℤ) ^ (m.v + m.s) *
          (labelZ k i ^ m.u * labelZ l j ^ m.v *
            (needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num ^ m.s *
            ((needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).den : ℤ) ^ (3 - m.s)) := by
          rw [neg_eq_neg_one_mul (labelZ l j), neg_eq_neg_one_mul (needCentre k l ⟨i, j, 1, 1, 0, 0, 0⟩).num,
            mul_pow, mul_pow, pow_add]
          ring
      _ = _ := by rw [neg_one_pow_of_even hvs, one_mul]

/-- Check every column satisfies the reflection parity condition for `(k, l)`. -/
def checkColParities (k l : ℕ) (cs : List (Col 3)) : Bool :=
  cs.all fun c => Nat.beq ((c.u + (k - 1) * c.s) % 2) 0 && Nat.beq ((c.v + (l - 1) * c.s) % 2) 0

/-- Check every `(i, j)` pair maps to a representative matching `(i, j)` up to reflection. -/
def checkRepMap {R : ℕ} (k l : ℕ) (repNeed : Fin R → Need) (repOf : ℕ → ℕ → Fin R) : Bool :=
  (List.range k).all fun i =>
  (List.range l).all fun j =>
    let r := repNeed (repOf i j)
    Nat.beq r.x 1 && Nat.beq r.y 1 && Nat.beq r.r 0 && Nat.beq r.d 0 && Nat.beq r.t 0 &&
    (Nat.beq r.i i || Nat.beq r.i (k - 1 - i)) &&
    (Nat.beq r.j j || Nat.beq r.j (l - 1 - j))

theorem homogeneousCoverCheck_of_rep {N R : ℕ} (k l : ℕ)
    (cols : Fin N → Col 3)
    (repNeed : Fin R → Need)
    (repOf : ℕ → ℕ → Fin R)
    (hpar : ∀ c : Fin N, ((cols c).u + (k - 1) * (cols c).s) % 2 = 0 ∧
      ((cols c).v + (l - 1) * (cols c).s) % 2 = 0)
    (hrep : checkRepMap k l repNeed repOf = true) :
    homogeneousCoverCheck k l 1 1 cols
      (fun r j => intEntry k l (repNeed r) (cols j))
      (fun a => [(repOf a.i a.j, (1 : ℚ))]) = true := by
  unfold homogeneousCoverCheck
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨hi, hj, hx, hy, hr, hd, ht⟩ := mem_needs_311 ha
  apply decide_eq_true
  intro j
  simp only [combine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hrep a.i (List.mem_range.mpr hi))
    a.j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hRx, hRy⟩, hRr⟩, hRd⟩, hRt⟩, hRi⟩, hRj⟩ := hcheck
  have hA : a = ⟨a.i, a.j, 1, 1, 0, 0, 0⟩ := by cases a; dsimp at *; subst hx hy hr hd ht; rfl
  set rn := repNeed (repOf a.i a.j)
  have hRN : rn = ⟨rn.i, rn.j, 1, 1, 0, 0, 0⟩ := by
    rcases rn with ⟨ri, rj, rx, ry, rr, rd, rt⟩
    dsimp only at hRx hRy hRr hRd hRt
    subst hRx hRy hRr hRd hRt
    rfl
  have heqZ : intEntry k l a (cols j) = intEntry k l rn (cols j) := by
    rw [hA, hRN]
    have ⟨hpU, hpV⟩ := hpar j
    rcases hRi with hiEq | hiRefl
    · rcases hRj with hjEq | hjRefl
      · rw [hiEq, hjEq]
      · rw [hiEq, hjRefl, intEntry_reflect_j hi hj (cols j) hpV]
    · rcases hRj with hjEq | hjRefl
      · rw [hiRefl, hjEq, intEntry_reflect_i hi hj (cols j) hpU]
      · rw [hiRefl, hjRefl, intEntry_reflect_i (by omega : a.i < k) (by omega : l - 1 - a.j < l) (cols j) hpU,
          intEntry_reflect_j hi hj (cols j) hpV]
  exact_mod_cast heqZ

/-! ### 2. Row scaling into tiny `< 1009` modular entries -/

def rowScale (k l : ℕ) (a : Need) : ZMod 1009 :=
  ((needCentre k l a).den : ZMod 1009) ^ 3 * ((tagZ l a.j : ZMod 1009)⁻¹) ^ 3

theorem rowScale_ne_zero {k l : ℕ} {a : Need}
    (hi : a.i < k) (hj : a.j < l) (hx : a.x = 1) (hy : a.y = 1)
    (hr : a.r = 0) (hd : a.d = 0) (ht : a.t = 0)
    (_hk : k ≤ 504) (hl : l ≤ 504) :
    rowScale k l a ≠ 0 := by
  have hA : a = ⟨a.i, a.j, 1, 1, 0, 0, 0⟩ := by cases a; dsimp at *; subst hx hy hr hd ht; rfl
  rw [hA]
  unfold rowScale
  apply mul_ne_zero
  · exact pow_ne_zero 3 (needCentre_den_mod_ne_zero hi hj _hk hl)
  · exact pow_ne_zero 3 (inv_ne_zero (tagZ_mod_ne_zero hj hl))

def scaledEntryZMod (k l : ℕ) (a : Need) (m : Col 3) : ZMod 1009 :=
  (labelZ k a.i : ZMod 1009) ^ m.u *
  (labelZ l a.j : ZMod 1009) ^ m.v *
  (tagZ k a.i : ZMod 1009) ^ m.s *
  (tagZ l a.j : ZMod 1009) ^ (3 - m.s)

theorem intEntry_mod_eq_rowScale_mul {k l : ℕ} {a : Need} (m : Col 3)
    (hi : a.i < k) (hj : a.j < l) (hx : a.x = 1) (hy : a.y = 1)
    (hr : a.r = 0) (hd : a.d = 0) (ht : a.t = 0)
    (_hk : k ≤ 504) (hl : l ≤ 504) :
    (intEntry k l a m : ZMod 1009) = rowScale k l a * scaledEntryZMod k l a m := by
  have hA : a = ⟨a.i, a.j, 1, 1, 0, 0, 0⟩ := by cases a; dsimp at *; subst hx hy hr hd ht; rfl
  rw [hA, intEntry_311_eq]
  unfold rowScale scaledEntryZMod
  set q := needCentre k l ⟨a.i, a.j, 1, 1, 0, 0, 0⟩
  have hq : q = (tagZ k a.i : ℚ) / (tagZ l a.j : ℚ) := needCentre_311 hi hj
  have htL_neQ : (tagZ l a.j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (tagZ_ne_zero hj)
  have hqden_neQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hmulQ : (q.num : ℚ) * (tagZ l a.j : ℚ) = (tagZ k a.i : ℚ) * (q.den : ℚ) := by
    have := (Rat.num_div_den q).trans hq
    field_simp [hqden_neQ, htL_neQ] at this
    linarith
  have hmulZ : (q.num : ZMod 1009) * (tagZ l a.j : ZMod 1009) =
      (tagZ k a.i : ZMod 1009) * (q.den : ZMod 1009) := by
    have hZ : q.num * tagZ l a.j = tagZ k a.i * (q.den : ℤ) := by exact_mod_cast hmulQ
    have := congrArg (fun z : ℤ => (z : ZMod 1009)) hZ
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  have htL_ne : (tagZ l a.j : ZMod 1009) ≠ 0 := tagZ_mod_ne_zero hj hl
  have hs_le : m.s ≤ 3 := m.bound
  have hs_add : m.s + (3 - m.s) = 3 := by omega
  have hfrac : (q.num : ZMod 1009) =
      (tagZ k a.i : ZMod 1009) * (q.den : ZMod 1009) * (tagZ l a.j : ZMod 1009)⁻¹ := by
    calc (q.num : ZMod 1009)
        = (q.num : ZMod 1009) * (tagZ l a.j : ZMod 1009) * (tagZ l a.j : ZMod 1009)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ htL_ne, mul_one]
      _ = _ := by rw [hmulZ]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hfrac]
  have hinv_cancel : (tagZ l a.j : ZMod 1009)⁻¹ ^ (3 - m.s) * (tagZ l a.j : ZMod 1009) ^ (3 - m.s) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ htL_ne, one_pow]
  have hden_add : (q.den : ZMod 1009) ^ m.s * (q.den : ZMod 1009) ^ (3 - m.s) = (q.den : ZMod 1009) ^ 3 := by
    rw [← pow_add, hs_add]
  have htL_inv_add : (tagZ l a.j : ZMod 1009)⁻¹ ^ m.s * (tagZ l a.j : ZMod 1009)⁻¹ ^ (3 - m.s) =
      (tagZ l a.j : ZMod 1009)⁻¹ ^ 3 := by
    rw [← pow_add, hs_add]
  rw [mul_pow, mul_pow]
  calc
    (labelZ k a.i : ZMod 1009) ^ m.u * (labelZ l a.j : ZMod 1009) ^ m.v *
        ((tagZ k a.i : ZMod 1009) ^ m.s * (q.den : ZMod 1009) ^ m.s * (tagZ l a.j : ZMod 1009)⁻¹ ^ m.s) *
        (q.den : ZMod 1009) ^ (3 - m.s)
      = ((q.den : ZMod 1009) ^ m.s * (q.den : ZMod 1009) ^ (3 - m.s)) *
        ((tagZ l a.j : ZMod 1009)⁻¹ ^ m.s * 1) *
        ((labelZ k a.i : ZMod 1009) ^ m.u * (labelZ l a.j : ZMod 1009) ^ m.v *
          (tagZ k a.i : ZMod 1009) ^ m.s) := by ring
    _ = ((q.den : ZMod 1009) ^ 3) *
        ((tagZ l a.j : ZMod 1009)⁻¹ ^ m.s *
          ((tagZ l a.j : ZMod 1009)⁻¹ ^ (3 - m.s) * (tagZ l a.j : ZMod 1009) ^ (3 - m.s))) *
        ((labelZ k a.i : ZMod 1009) ^ m.u * (labelZ l a.j : ZMod 1009) ^ m.v *
          (tagZ k a.i : ZMod 1009) ^ m.s) := by rw [hden_add, hinv_cancel]
    _ = (q.den : ZMod 1009) ^ 3 *
        ((tagZ l a.j : ZMod 1009)⁻¹ ^ m.s * (tagZ l a.j : ZMod 1009)⁻¹ ^ (3 - m.s)) *
        ((labelZ k a.i : ZMod 1009) ^ m.u * (labelZ l a.j : ZMod 1009) ^ m.v *
          (tagZ k a.i : ZMod 1009) ^ m.s * (tagZ l a.j : ZMod 1009) ^ (3 - m.s)) := by ring
    _ = _ := by rw [htL_inv_add]

theorem pivot_nonzero_of_scaled {N R free : ℕ}
    (U : Matrix (Fin R) (Fin N) ℤ)
    (pivot : Fin R ⊕ Fin free ≃ Fin N)
    (c : Fin R → ZMod 1009) (hc : ∀ r, c r ≠ 0)
    (S : Matrix (Fin R) (Fin N) (ZMod 1009))
    (hS : ∀ r j, (U r j : ZMod 1009) = c r * S r j)
    (inv : Matrix (Fin R) (Fin R) (ZMod 1009))
    (hinv : inv * (S.submatrix id (fun j => pivot (Sum.inl j))) = 1) :
    ((pivotBlock U pivot).det : ZMod 1009) ≠ 0 := by
  have hdet_eq : reduceMat 1009 (pivotBlock U pivot) =
      Matrix.diagonal c * S.submatrix id (fun j => pivot (Sum.inl j)) := by
    ext r j
    simp only [reduceMat, pivotBlock, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_mul, Int.coe_castRingHom]
    exact hS r (pivot (Sum.inl j))
  rw [reduceMat_det, hdet_eq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (fun r _ => hc r)
  · have hm := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hm
    intro hz
    rw [hz, mul_zero] at hm
    exact zero_ne_one hm

theorem kernel_of_scaled {N R : ℕ}
    (U : Matrix (Fin R) (Fin N) ℤ)
    (c : Fin R → ZMod 1009)
    (S : Matrix (Fin R) (Fin N) (ZMod 1009))
    (hS : ∀ r j, (U r j : ZMod 1009) = c r * S r j)
    (z : Fin N → ZMod 1009)
    (hz : S *ᵥ z = 0) :
    reduceMat 1009 U *ᵥ z = 0 := by
  funext r
  have hr := congrFun hz r
  change (∑ j : Fin N, (U r j : ZMod 1009) * z j) = 0
  calc
    (∑ j : Fin N, (U r j : ZMod 1009) * z j)
      = ∑ j : Fin N, c r * (S r j * z j) := by
          apply Finset.sum_congr rfl; intro j _; rw [hS r j, mul_assoc]
    _ = c r * (∑ j : Fin N, S r j * z j) := (Finset.mul_sum _ _ _).symm
    _ = 0 := by change c r * (S *ᵥ z) r = 0; rw [hr]; simp

/-! ### 3. Pure `Nat` modular helpers for fast kernel checking -/

def intMod1009 (z : ℤ) : Nat := (z.emod 1009).toNat

theorem intMod1009_sound (z : ℤ) : (intMod1009 z : ZMod 1009) = (z : ZMod 1009) := by
  unfold intMod1009
  have hnonneg : 0 ≤ z.emod 1009 := Int.emod_nonneg z (by decide)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  have hdiv : z = 1009 * (z.ediv 1009) + z.emod 1009 := (Int.mul_ediv_add_emod z 1009).symm
  conv_rhs => rw [hdiv]
  simp only [Int.cast_add, Int.cast_mul, show ((1009 : ℤ) : ZMod 1009) = 0 by decide,
    zero_mul, zero_add]

def powMod1009 (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => powMod1009 b e * b % 1009

theorem powMod1009_sound (b e : Nat) : (powMod1009 b e : ZMod 1009) = (b : ZMod 1009) ^ e := by
  induction e with
  | zero => simp [powMod1009]
  | succ e ih =>
    unfold powMod1009
    rw [ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

def tagModAux (k i : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
    if j == i then tagModAux k i j acc
    else tagModAux k i j (acc * intMod1009 (labelZ k i - labelZ k j) % 1009)

def tagModNat (k i : ℕ) : ℕ := tagModAux k i k 1

theorem tagModAux_sound (k i m acc : ℕ) :
    (tagModAux k i m acc : ZMod 1009) =
      (acc : ZMod 1009) * ∏ j ∈ (Finset.range m).erase i, ((labelZ k i - labelZ k j : ℤ) : ZMod 1009) := by
  induction m generalizing acc with
  | zero => simp [tagModAux]
  | succ m ih =>
    unfold tagModAux
    by_cases hmi : m = i
    · subst hmi
      simp only [beq_self_eq_true, ite_true]
      rw [ih]
      have : (Finset.range (m + 1)).erase m = (Finset.range m).erase m := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [this]
    · have hbeq : (m == i) = false := beq_false_of_ne hmi
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]; rw [ih]
      have hmem : m ∈ (Finset.range (m + 1)).erase i :=
        Finset.mem_erase.mpr ⟨hmi, Finset.mem_range.mpr (by omega)⟩
      have herase : ((Finset.range (m + 1)).erase i).erase m = (Finset.range m).erase i := by
        ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [← Finset.mul_prod_erase _ _ hmem, herase, ZMod.natCast_mod, Nat.cast_mul, intMod1009_sound]
      ring

theorem tagModNat_sound (k i : ℕ) :
    (tagModNat k i : ZMod 1009) = (tagZ k i : ZMod 1009) := by
  unfold tagModNat tagZ
  rw [tagModAux_sound, Nat.cast_one, one_mul, Int.cast_prod]

def scaledEntryNat (i0 j0 tK tL : Nat) (c : Col 3) : Nat :=
  powMod1009 i0 c.u * powMod1009 j0 c.v % 1009 *
    (powMod1009 tK c.s * powMod1009 tL (3 - c.s) % 1009) % 1009

theorem scaledEntryNat_sound (k l i j : ℕ) (c : Col 3) :
    (scaledEntryNat (intMod1009 (labelZ k i)) (intMod1009 (labelZ l j))
      (tagModNat k i) (tagModNat l j) c : ZMod 1009) =
    scaledEntryZMod k l ⟨i, j, 1, 1, 0, 0, 0⟩ c := by
  unfold scaledEntryNat scaledEntryZMod
  simp only [ZMod.natCast_mod, Nat.cast_mul, powMod1009_sound, intMod1009_sound, tagModNat_sound]
  ring

def checkScaledRow (i0 j0 tK tL : Nat) : List (Col 3) → List Nat → Bool
  | [], [] => true
  | c :: cs, v :: vs =>
    Nat.beq (scaledEntryNat i0 j0 tK tL c) v && checkScaledRow i0 j0 tK tL cs vs
  | _, _ => false

theorem checkScaledRow_sound (i0 j0 tK tL : Nat) (cs : List (Col 3)) (vs : List Nat)
    (h : checkScaledRow i0 j0 tK tL cs vs = true) (j : Nat) (hj : j < cs.length) :
    vs.getD j 0 = scaledEntryNat i0 j0 tK tL (cs.getD j ⟨0, 0, 0, by decide⟩) := by
  induction cs generalizing vs j with
  | nil => simp at hj
  | cons c cs ih =>
    cases vs with
    | nil => simp [checkScaledRow] at h
    | cons v vs =>
      simp only [checkScaledRow, Bool.and_eq_true, Nat.beq_eq] at h
      cases j with
      | zero => simpa using h.1.symm
      | succ j => exact ih vs h.2 j (by simpa using hj)

/-! ### 4. Zero-short-circuit `dotNat` and chunked matrix/kernel checks -/

def dotNat : List Nat → List Nat → Nat
  | a :: as, b :: bs =>
    if Nat.beq a 0 || Nat.beq b 0 then dotNat as bs
    else a * b + dotNat as bs
  | _, _ => 0

theorem dotNat_sound_len {R : ℕ} (as bs : List Nat) (ha : as.length = R) (hb : bs.length = R) :
    (dotNat as bs : ZMod 1009) =
      ∑ k : Fin R, (as.getD k.val 0 : ZMod 1009) * (bs.getD k.val 0 : ZMod 1009) := by
  induction R generalizing as bs with
  | zero =>
    cases as with
    | nil =>
      cases bs with
      | nil => simp [dotNat]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | succ R ih =>
    cases as with
    | nil => simp at ha
    | cons a as =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        have ha' : as.length = R := by simpa using ha
        have hb' : bs.length = R := by simpa using hb
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [← ih as bs ha' hb']
        by_cases h0 : a = 0 ∨ b = 0
        · rcases h0 with rfl | rfl
          · have hbt : (Nat.beq 0 0 || Nat.beq b 0) = true := by simp
            change ((if (Nat.beq 0 0 || Nat.beq b 0) = true then dotNat as bs else 0 * b + dotNat as bs : Nat) : ZMod 1009) = _
            rw [hbt]; simp
          · have hbt : (Nat.beq a 0 || Nat.beq 0 0) = true := by simp
            change ((if (Nat.beq a 0 || Nat.beq 0 0) = true then dotNat as bs else a * 0 + dotNat as bs : Nat) : ZMod 1009) = _
            rw [hbt]; simp
        · have hne : a ≠ 0 ∧ b ≠ 0 := not_or.mp h0
          have hbf : (Nat.beq a 0 || Nat.beq b 0) = false := by
            cases ha0 : Nat.beq a 0
            · cases hb0 : Nat.beq b 0
              · rfl
              · exact absurd (Nat.beq_eq.mp hb0) hne.2
            · exact absurd (Nat.beq_eq.mp ha0) hne.1
          change ((if (Nat.beq a 0 || Nat.beq b 0) = true then dotNat as bs else a * b + dotNat as bs : Nat) : ZMod 1009) = _
          rw [hbf]; simp only [Bool.false_eq_true, ite_false]
          rw [Nat.cast_add, Nat.cast_mul]

/-- Check row `i` of `inv * piv = 1` using transposed columns `pivCols`. -/
def checkInvRow (invRow : List Nat) : List (List Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | col :: cols, target, cur =>
    let expected := if Nat.beq cur target then 1 else 0
    Nat.beq (dotNat invRow col % 1009) expected && checkInvRow invRow cols target (cur + 1)

theorem checkInvRow_sound (invRow : List Nat) (pivCols : List (List Nat))
    (target cur : Nat)
    (h : checkInvRow invRow pivCols target cur = true)
    (j : Nat) (hj : j < pivCols.length) :
    dotNat invRow (pivCols.getD j []) % 1009 = if cur + j = target then 1 else 0 := by
  induction pivCols generalizing cur j with
  | nil => simp at hj
  | cons col cols ih =>
    simp only [checkInvRow, Bool.and_eq_true, Nat.beq_eq] at h
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, add_zero]
      simpa [Nat.beq_eq] using h.1
    | succ j =>
      have := ih (cur + 1) h.2 j (by simpa using hj)
      simpa [show cur + 1 + j = cur + (j + 1) by omega] using this

/-- Check a chunk of rows of `invRows` starting at row index `start`. -/
def checkInvChunk (pivCols : List (List Nat)) : List (List Nat) → Nat → Bool
  | [], _ => true
  | r :: rs, idx => checkInvRow r pivCols idx 0 && checkInvChunk pivCols rs (idx + 1)

theorem checkInvChunk_sound (pivCols : List (List Nat)) (rows : List (List Nat)) (start : Nat)
    (h : checkInvChunk pivCols rows start = true)
    (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < pivCols.length) :
    dotNat (rows.getD i []) (pivCols.getD j []) % 1009 = if j = start + i then 1 else 0 := by
  induction rows generalizing start i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [checkInvChunk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have := checkInvRow_sound r pivCols start 0 h.1 j hj
      simpa using this
    | succ i =>
      have := ih (start + 1) h.2 i (by simpa using hi)
      simpa [show start + 1 + i = start + (i + 1) by omega] using this

/-- Verify `pivCols[j][i] = scaledRows[i][j]` for `i < R, j < R` using structural head peeling. -/
def extractRowPrefix : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: extractRowPrefix n xs

def checkColTranspose (R : Nat) (scaledRows : List (List Nat)) (pivCols : List (List Nat)) : Bool :=
  Nat.beq (scaledRows.length) R &&
  Nat.beq (pivCols.length) R &&
  (List.range R).all fun j =>
    Nat.beq (pivCols.getD j []).length R &&
    (List.range R).all fun i =>
      Nat.beq ((pivCols.getD j []).getD i 0) ((scaledRows.getD i []).getD j 0)

theorem checkColTranspose_sound {R : ℕ} (scaledRows pivCols : List (List Nat))
    (h : checkColTranspose R scaledRows pivCols = true) :
    pivCols.length = R ∧
    (∀ j < R, (pivCols.getD j []).length = R) ∧
    (∀ j < R, ∀ i < R, (pivCols.getD j []).getD i 0 = (scaledRows.getD i []).getD j 0) := by
  simp only [checkColTranspose, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨_, hplen⟩, hall⟩ := h
  refine ⟨hplen, ?_, ?_⟩
  · intro j hj
    have hjh := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hjh
    exact hjh.1
  · intro j hj i hi
    have hjh := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hjh
    have hih := List.all_eq_true.mp hjh.2 i (List.mem_range.mpr hi)
    exact (Nat.beq_eq.mp hih)

/-- Check a chunk of kernel vectors against all scaled rows. -/
def checkKernelVec (scaledRows : List (List Nat)) (z : List Nat) : Bool :=
  scaledRows.all fun r => Nat.beq (dotNat r z % 1009) 0

def checkKernelChunk (scaledRows : List (List Nat)) (zs : List (List Nat)) : Bool :=
  zs.all fun z => checkKernelVec scaledRows z

theorem kernel_of_checkKernelVec {N R : ℕ}
    (U : Matrix (Fin R) (Fin N) ℤ)
    (c : Fin R → ZMod 1009)
    (scaledRows : List (List Nat))
    (hSRlen : ∀ i < R, (scaledRows.getD i []).length = N)
    (hS : ∀ (i : Fin R) (j : Fin N),
      (U i j : ZMod 1009) = c i * ((scaledRows.getD i.val []).getD j.val 0 : ZMod 1009))
    (zList : List Nat) (hzlen : zList.length = N)
    (hchk : checkKernelVec scaledRows zList = true)
    (hrows : scaledRows.length = R) :
    reduceMat 1009 U *ᵥ (fun j : Fin N => (zList.getD j.val 0 : ZMod 1009)) = 0 := by
  let S : Matrix (Fin R) (Fin N) (ZMod 1009) :=
    fun i j => ((scaledRows.getD i.val []).getD j.val 0 : ZMod 1009)
  apply kernel_of_scaled U c S hS
  funext i
  have hmem : scaledRows.getD i.val [] ∈ scaledRows := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hrow := List.all_eq_true.mp hchk (scaledRows.getD i.val []) hmem
  have hmod : dotNat (scaledRows.getD i.val []) zList % 1009 = 0 := Nat.beq_eq.mp hrow
  have hz : (dotNat (scaledRows.getD i.val []) zList : ZMod 1009) = 0 := by
    rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
  rw [dotNat_sound_len _ _ (hSRlen i.val i.isLt) hzlen] at hz
  exact hz

/-! ### 5. Fast top-column extraction, homogeneous evaluation, and Horner checks -/

def checkTopList (k l d : ℕ) (W : ℤ) (cols : List (Col 3)) (idx : Nat) : List Nat → Bool
  | top =>
    match cols with
    | [] => top.isEmpty
    | c :: cs =>
      if columnWeight k l d c.u c.v c.s == W then
        match top with
        | t :: ts => Nat.beq idx t && checkTopList k l d W cs (idx + 1) ts
        | [] => false
      else
        checkTopList k l d W cs (idx + 1) top

theorem checkTopList_sound (k l d : ℕ) (W : ℤ) (cols : List (Col 3)) (idx : Nat) (top : List Nat)
    (h : checkTopList k l d W cols idx top = true) :
    top.Nodup ∧
    (∀ t ∈ top, idx ≤ t ∧ t < idx + cols.length) ∧
    (∀ j < cols.length,
      (columnWeight k l d (cols.getD j ⟨0, 0, 0, by decide⟩).u
        (cols.getD j ⟨0, 0, 0, by decide⟩).v
        (cols.getD j ⟨0, 0, 0, by decide⟩).s = W) ↔ idx + j ∈ top) := by
  induction cols generalizing idx top with
  | nil =>
    cases top with
    | nil => simp
    | cons t ts => simp [checkTopList] at h
  | cons c cs ih =>
    unfold checkTopList at h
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
      change checkTopList k l d W cs (idx + 1) top = true at h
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

def checkWeightLe (k l d : ℕ) (W : ℤ) (cols : List (Col 3)) : Bool :=
  cols.all fun c => decide (IntegerTiedLeading.integerWeight k l d c ≤ W)

theorem checkWeightLe_sound {N : ℕ} (k l d : ℕ) (W : ℤ) (colsL : List (Col 3))
    (hlen : colsL.length = N) (h : checkWeightLe k l d W colsL = true) :
    ∀ i : Fin N, IntegerTiedLeading.integerWeight k l d (colsL.getD i.val ⟨0, 0, 0, by decide⟩) ≤ W := by
  intro i
  have hmem : colsL.getD i.val ⟨0, 0, 0, by decide⟩ ∈ colsL := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

def checkExpBounds (l : ℕ) (lo hi : ℤ) (colsL : List (Col 3)) (top : List Nat) : Bool :=
  top.all fun i =>
    let c := colsL.getD i ⟨0, 0, 0, by decide⟩
    let h := lateExponent l c.v c.s
    decide (lo ≤ h ∧ h ≤ hi)

theorem checkExpBounds_sound {N : ℕ} (l : ℕ) (lo hi : ℤ) (colsL : List (Col 3))
    (top : List Nat) (h : checkExpBounds l lo hi colsL top = true)
    (topS : Finset (Fin N)) (htop : ∀ i : Fin N, i ∈ topS ↔ i.val ∈ top) :
    ∀ i ∈ topS,
      lo ≤ lateExponent l (colsL.getD i.val ⟨0, 0, 0, by decide⟩).v
          (colsL.getD i.val ⟨0, 0, 0, by decide⟩).s ∧
      lateExponent l (colsL.getD i.val ⟨0, 0, 0, by decide⟩).v
          (colsL.getD i.val ⟨0, 0, 0, by decide⟩).s ≤ hi := by
  intro i hiS
  exact of_decide_eq_true (List.all_eq_true.mp h i.val ((htop i).mp hiS))

/-- Accumulate `w` modulo `1009` into index `idx` of coefficient list `cs`. -/
def addAtMod (cs : List Nat) (idx w : Nat) : List Nat :=
  match cs, idx with
  | [], _ => []
  | c :: rest, 0 => (c + w) % 1009 :: rest
  | c :: rest, idx + 1 => c :: addAtMod rest idx w

/-- Ascending-order homogeneous polynomial evaluation `∑ c_i a^i b^(d-i)`. -/
def evalHomogFrom : List Nat → Nat → Nat → ZMod 1009 → ZMod 1009 → ZMod 1009
  | [], _, _, _, _ => 0
  | c :: cs, i, d, a, b =>
    (c : ZMod 1009) * a ^ i * b ^ (d - i) + evalHomogFrom cs (i + 1) d a b

theorem evalHomogFrom_replicate_zero (n i d : Nat) (a b : ZMod 1009) :
    evalHomogFrom (List.replicate n 0) i d a b = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evalHomogFrom, ih]

theorem evalHomogFrom_addAtMod (cs : List Nat) (idx w start d : Nat) (a b : ZMod 1009)
    (hidx : idx < cs.length) :
    evalHomogFrom (addAtMod cs idx w) start d a b =
      evalHomogFrom cs start d a b + (w : ZMod 1009) * a ^ (start + idx) * b ^ (d - (start + idx)) := by
  induction cs generalizing idx start with
  | nil => simp at hidx
  | cons c cs ih =>
    cases idx with
    | zero =>
      simp only [addAtMod, evalHomogFrom, ZMod.natCast_mod, Nat.cast_add, add_zero]
      ring
    | succ idx =>
      simp only [addAtMod, evalHomogFrom]
      rw [ih idx (start + 1) (by simpa using hidx)]
      rw [show start + 1 + idx = start + (idx + 1) by omega]
      ring

def topAccum (l d : ℕ) (colsL : List (Col 3)) (lo : ℤ) (zList : List Nat)
    (top : List Nat) (cs : List Nat) : List Nat :=
  match top with
  | [] => cs
  | i :: is =>
    let col := colsL.getD i ⟨0, 0, 0, by decide⟩
    let w := zList.getD i 0 * powMod1009 (d % 1009) col.s % 1009
    let idx := (lateExponent l col.v col.s - lo).toNat
    topAccum l d colsL lo zList is (addAtMod cs idx w)

theorem topAccum_length (l d : ℕ) (colsL : List (Col 3)) (lo : ℤ) (zList : List Nat)
    (top : List Nat) (cs : List Nat) :
    (topAccum l d colsL lo zList top cs).length = cs.length := by
  induction top generalizing cs with
  | nil => rfl
  | cons i is ih =>
    have hlen : ∀ (xs : List Nat) (idx w : Nat), (addAtMod xs idx w).length = xs.length := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons x xs ihx =>
        intro idx w; cases idx <;> simp [addAtMod, ihx]
    simp only [topAccum, ih, hlen]

theorem evalHomogFrom_topAccum (l d : ℕ) (colsL : List (Col 3)) (lo hi : ℤ)
    (zList : List Nat) (top : List Nat) (cs : List Nat)
    (a b : ZMod 1009)
    (hbd : ∀ i ∈ top,
      let col := colsL.getD i ⟨0, 0, 0, by decide⟩
      (lateExponent l col.v col.s - lo).toNat < cs.length ∧
      lo ≤ lateExponent l col.v col.s ∧ lateExponent l col.v col.s ≤ hi)
    (hd : cs.length = (hi - lo).toNat + 1) :
    evalHomogFrom (topAccum l d colsL lo zList top cs) 0 (hi - lo).toNat a b =
      evalHomogFrom cs 0 (hi - lo).toNat a b +
        (top.map fun i =>
          let col := colsL.getD i ⟨0, 0, 0, by decide⟩
          let h := lateExponent l col.v col.s
          (zList.getD i 0 : ZMod 1009) * (d : ZMod 1009) ^ col.s *
            a ^ (h - lo).toNat * b ^ (hi - h).toNat).sum := by
  induction top generalizing cs with
  | nil => simp [topAccum]
  | cons i is ih =>
    have ⟨hidx, hlo, hhi⟩ := hbd i (by simp)
    have hrest : ∀ j ∈ is,
        let col := colsL.getD j ⟨0, 0, 0, by decide⟩
        (lateExponent l col.v col.s - lo).toNat < (addAtMod cs ((lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s - lo).toNat) (zList.getD i 0 * powMod1009 (d % 1009) (colsL.getD i ⟨0, 0, 0, by decide⟩).s % 1009)).length ∧
        lo ≤ lateExponent l col.v col.s ∧ lateExponent l col.v col.s ≤ hi := by
      intro j hj
      have := hbd j (by simp [hj])
      have hlen : ∀ (xs : List Nat) (idx w : Nat), (addAtMod xs idx w).length = xs.length := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x xs ihx =>
          intro idx w; cases idx <;> simp [addAtMod, ihx]
      simpa [hlen] using this
    have hd' : (addAtMod cs ((lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s - lo).toNat) (zList.getD i 0 * powMod1009 (d % 1009) (colsL.getD i ⟨0, 0, 0, by decide⟩).s % 1009)).length = (hi - lo).toNat + 1 := by
      have hlen : ∀ (xs : List Nat) (idx w : Nat), (addAtMod xs idx w).length = xs.length := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x xs ihx =>
          intro idx w; cases idx <;> simp [addAtMod, ihx]
      simpa [hlen] using hd
    unfold topAccum
    rw [ih _ hrest hd', evalHomogFrom_addAtMod _ _ _ _ _ _ _ hidx]
    simp only [List.map_cons, List.sum_cons, zero_add, ZMod.natCast_mod, Nat.cast_mul,
      powMod1009_sound]
    have hsub : (hi - lo).toNat - (lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s - lo).toNat =
        (hi - lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s).toNat := by
      omega
    rw [hsub]
    ring

theorem value_eq_evalHomog {k l d N : ℕ}
    (sys : MonomialSystem k l d 1009)
    (colsL : List (Col 3))
    (_hsysN : sys.N = N)
    (top : List Nat) (hnd : top.Nodup) (hlt : ∀ i ∈ top, i < sys.N)
    (htopS : sys.top = (top.pmap (fun i hi => (⟨i, hi⟩ : Fin sys.N)) hlt).toFinset)
    (hcols : ∀ i : Fin sys.N, (sys.cols i).v = (colsL.getD i.val ⟨0, 0, 0, by decide⟩).v ∧
      (sys.cols i).s = (colsL.getD i.val ⟨0, 0, 0, by decide⟩).s)
    (zList : List Nat)
    (poly : List Nat)
    (hpoly : topAccum l d colsL sys.lo zList top (List.replicate ((sys.hi - sys.lo).toNat + 1) 0) = poly)
    (a b : ZMod 1009) :
    sys.value (fun i : Fin sys.N => (zList.getD i.val 0 : ZMod 1009)) a b =
      evalHomogFrom poly 0 (sys.hi - sys.lo).toNat a b := by
  have hbd : ∀ i ∈ top,
      let col := colsL.getD i ⟨0, 0, 0, by decide⟩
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
    have h1' : sys.lo ≤ lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s := h1
    have h2' : lateExponent l (colsL.getD i ⟨0, 0, 0, by decide⟩).v (colsL.getD i ⟨0, 0, 0, by decide⟩).s ≤ sys.hi := h2
    exact ⟨by omega, h1', h2'⟩
  rw [← hpoly, evalHomogFrom_topAccum l d colsL sys.lo sys.hi zList top _ a b hbd (List.length_replicate)]
  rw [evalHomogFrom_replicate_zero, zero_add]
  unfold MonomialSystem.value homogeneousTopLinear
  rw [htopS]
  have hnd' : (top.pmap (fun i hi => (⟨i, hi⟩ : Fin sys.N)) hlt).Nodup := by
    exact List.Nodup.pmap (by intro a _ b _ h; exact congrArg Fin.val h) hnd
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

/-- Fast pure-`Nat` Horner evaluation on reversed coefficient list `[c_D, ..., c_0]`. -/
def evalHornerRev (cs : List Nat) (t : Nat) : Nat :=
  cs.foldl (fun acc c => (acc * t + c) % 1009) 0

private theorem evalHomogFrom_one_irrel (cs : List Nat) (start d₁ d₂ : Nat) (x : ZMod 1009) :
    evalHomogFrom cs start d₁ x 1 = evalHomogFrom cs start d₂ x 1 := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalHomogFrom, one_pow, mul_one, ih (start + 1)]

private theorem evalHornerAux_sound (cs : List Nat) (t acc : Nat) :
    ((cs.foldl (fun acc c => (acc * t + c) % 1009) acc : Nat) : ZMod 1009) =
      (acc : ZMod 1009) * (t : ZMod 1009) ^ cs.length +
        evalHomogFrom cs.reverse 0 (cs.length - 1) (t : ZMod 1009) 1 := by
  induction cs generalizing acc with
  | nil => simp [evalHomogFrom]
  | cons c cs ih =>
    rw [List.foldl_cons, List.length_cons, List.reverse_cons]
    rw [ih]
    have hpow : ∀ (xs : List Nat) (start d : Nat) (x : ZMod 1009),
        evalHomogFrom (xs ++ [c]) start d x 1 =
          evalHomogFrom xs start d x 1 + (c : ZMod 1009) * x ^ (start + xs.length) := by
      intro xs; induction xs with
      | nil => intro start d x; simp [evalHomogFrom]
      | cons y ys ihy =>
        intro start d x
        simp only [List.cons_append, evalHomogFrom, List.length_cons]
        rw [ihy (start + 1) d x]
        rw [show start + 1 + ys.length = start + (ys.length + 1) by omega]
        ring
    rw [hpow, List.length_reverse, zero_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, pow_succ]
    rw [evalHomogFrom_one_irrel cs.reverse 0 (cs.length + 1 - 1) (cs.length - 1)]
    ring

theorem evalHornerRev_sound (cs : List Nat) (t : ZMod 1009) :
    (evalHornerRev cs.reverse t.val : ZMod 1009) =
      evalHomogFrom cs 0 (cs.length - 1) t 1 := by
  unfold evalHornerRev
  have := evalHornerAux_sound cs.reverse t.val 0
  simp only [List.reverse_reverse, List.length_reverse, Nat.cast_zero, zero_mul, zero_add,
    ZMod.natCast_zmod_val] at this
  exact this

/-- Short-circuit check: some polynomial in `polysRev` is nonzero at `t`. -/
def anyPolyNonzero (polysRev : List (List Nat)) (t : ZMod 1009) : Bool :=
  polysRev.any fun p => !(Nat.beq (evalHornerRev p t.val) 0)

theorem exists_nonzero_of_groups (polysRev : List (List Nat))
    (h0 : groupCheck (anyPolyNonzero polysRev) 0 = true)
    (h1 : groupCheck (anyPolyNonzero polysRev) 1 = true)
    (h2 : groupCheck (anyPolyNonzero polysRev) 2 = true)
    (h3 : groupCheck (anyPolyNonzero polysRev) 3 = true)
    (t : ZMod 1009) :
    ∃ p ∈ polysRev, (evalHornerRev p t.val : ZMod 1009) ≠ 0 := by
  have h := affine_of_groups (anyPolyNonzero polysRev) h0 h1 h2 h3 t
  obtain ⟨p, hp, hne⟩ := List.any_eq_true.mp h
  refine ⟨p, hp, ?_⟩
  have hneNat : evalHornerRev p t.val ≠ 0 := by
    intro he
    simp [he] at hne
  intro hz
  have hval : (evalHornerRev p t.val : ZMod 1009).val = 0 := by rw [hz]; rfl
  rw [ZMod.val_natCast] at hval
  have hlt : evalHornerRev p t.val < 1009 := by
    cases hpr : p.reverse with
    | nil =>
      have : p = [] := by simpa using congrArg List.reverse hpr
      subst this; simp [evalHornerRev]
    | cons last init =>
      have heq : p = init.reverse ++ [last] := by
        have := congrArg List.reverse hpr
        simpa only [List.reverse_reverse, List.reverse_cons] using this
      rw [heq]; unfold evalHornerRev
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hlt] at hval
  exact hneNat hval

theorem evalHomogFrom_one_zero (cs : List Nat) (start d : Nat)
    (hd : start + cs.length = d + 1) (hcs : cs ≠ []) :
    evalHomogFrom cs start d 1 0 = (cs.getLast hcs : ZMod 1009) := by
  induction cs generalizing start with
  | nil => exact absurd rfl hcs
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.length_singleton] at hd
      simp only [evalHomogFrom, List.getLast_singleton, one_pow, mul_one,
        show d - start = 0 by omega, pow_zero, add_zero]
    | cons c' cs' =>
      have hne : c' :: cs' ≠ [] := List.cons_ne_nil _ _
      have hpos : 0 < d - start := by simp at hd; omega
      change (c : ZMod 1009) * 1 ^ start * 0 ^ (d - start) +
        evalHomogFrom (c' :: cs') (start + 1) d 1 0 = ((c :: c' :: cs').getLast hcs : ZMod 1009)
      rw [one_pow, mul_one, zero_pow (Nat.ne_of_gt hpos), mul_zero, zero_add]
      rw [ih (start + 1) (by simp at hd ⊢; omega) hne]
      rfl


/-! ### 6. Generic `p`-parametric `List ℕ` modular matrix certificates (merged from `ca58f04`) -/

section GenericModChecks

variable {p : ℕ}

def dotZ : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotZ as bs
  | _, _ => 0

theorem dotZ_zipWith (xs ys : List ℕ) :
    dotZ xs ys = (List.zipWith (fun a b => a * b) xs ys).sum := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => simp [dotZ, ih]

def checkCols (p i : ℕ) : List ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | row, j, col :: cols =>
      decide (dotZ row col % p = if i = j then 1 else 0) && checkCols p i row (j + 1) cols

theorem checkCols_get (i : ℕ) (row : List ℕ) (j : ℕ) (cols : List (List ℕ))
    (h : checkCols p i row j cols = true) :
    ∀ k (hk : k < cols.length),
      dotZ row (cols[k]'hk) % p = if i = j + k then 1 else 0 := by
  induction cols generalizing j with
  | nil => intro k hk; simp at hk
  | cons col cols ih =>
    simp only [checkCols, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < cols.length := by simpa using hk
      have he := ih (j + 1) h.2 k' hk'
      have hjk : j + 1 + k' = j + (k' + 1) := by omega
      simpa [hjk] using he

theorem val_list_sum [NeZero p] (L : List (ZMod p)) :
    (L.sum).val = ((L.map fun x : ZMod p => x.val).sum) % p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ZMod.val_add, ih, List.map_cons, List.sum_cons, Nat.add_mod_mod]

theorem val_list_sum_prod [NeZero p] (L : List (ZMod p × ZMod p)) :
    ((L.map fun t : ZMod p × ZMod p => t.1 * t.2).sum).val =
      ((L.map fun t : ZMod p × ZMod p => t.1.val * t.2.val).sum) % p := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ZMod.val_add, ZMod.val_mul, ih, ← Nat.add_mod]

theorem zipWith_same {α : Type*} (h : α → α → ℕ) :
    ∀ L : List α, List.zipWith h L L = L.map (fun x => h x x)
  | [] => rfl
  | a :: as => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    rw [zipWith_same h as]

theorem dotZ_map_zipWith (R : ℕ) (f g : Fin R → ℕ) :
    dotZ (List.ofFn f) (List.ofFn g) =
      (List.ofFn fun k : Fin R => f k * g k).sum := by
  rw [dotZ_zipWith, List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map]
  rw [List.zipWith_map, zipWith_same]

theorem val_sum_mul_fin [NeZero p] {R : ℕ} (a b : Fin R → ZMod p) :
    ((∑ k : Fin R, a k * b k).val) =
      (dotZ (List.ofFn fun k : Fin R => (a k).val)
            (List.ofFn fun k : Fin R => (b k).val)) % p := by
  rw [Fin.sum_univ_def, dotZ_map_zipWith, List.ofFn_eq_map]
  have hL : (List.map (fun k : Fin R => a k * b k) (List.finRange R)) =
      (List.map (fun k : Fin R => (a k, b k)) (List.finRange R)).map
        (fun t : ZMod p × ZMod p => t.1 * t.2) := by
    simp [List.map_map, Function.comp_def]
  rw [hL, val_list_sum_prod]
  congr 1
  rw [List.map_map]
  simp [Function.comp_def]

def rowVals {R : ℕ} (M : Matrix (Fin R) (Fin R) (ZMod p)) (i : Fin R) : List ℕ :=
  List.ofFn fun j : Fin R => (M i j).val

def colVals {R : ℕ} (M : Matrix (Fin R) (Fin R) (ZMod p)) (j : Fin R) : List ℕ :=
  List.ofFn fun i : Fin R => (M i j).val

def rowsOK (p rowsLen colsLen : ℕ) (rows : List (List ℕ)) : Bool :=
  decide (rows.length = rowsLen) &&
    rows.all (fun r => decide (r.length = colsLen) && r.all (fun x => decide (x < p)))

theorem rowsOK_spec {rowsLen colsLen : ℕ} {rows : List (List ℕ)}
    (h : rowsOK p rowsLen colsLen rows = true) :
    rows.length = rowsLen ∧ (∀ r ∈ rows, r.length = colsLen) ∧
      (∀ r ∈ rows, ∀ x ∈ r, x < p) := by
  unfold rowsOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, ?_, ?_⟩
  · intro r hr
    have h2 := List.all_eq_true.mp h.2 r hr
    rw [Bool.and_eq_true] at h2
    exact of_decide_eq_true h2.1
  · intro r hr x hx
    have h2 := List.all_eq_true.mp h.2 r hr
    rw [Bool.and_eq_true] at h2
    exact of_decide_eq_true (List.all_eq_true.mp h2.2 x hx)

def matrixOfRows {R : ℕ} (rows : List (List ℕ)) : Matrix (Fin R) (Fin R) (ZMod p) :=
  fun i j => (((rows.getD i.val []).getD j.val 0 : ℕ) : ZMod p)

def matrixOfCols {R : ℕ} (cols : List (List ℕ)) : Matrix (Fin R) (Fin R) (ZMod p) :=
  fun i j => (((cols.getD j.val []).getD i.val 0 : ℕ) : ZMod p)

theorem rowVals_matrixOfRows {R : ℕ} (rows : List (List ℕ))
    (hrowslen : rows.length = R) (hrowlen : ∀ r ∈ rows, r.length = R)
    (hbound : ∀ r ∈ rows, ∀ x ∈ r, x < p) (i : Fin R) :
    rowVals (p := p) (matrixOfRows (p := p) (R := R) rows) i = rows.getD i.val [] := by
  have hi : i.val < rows.length := by rw [hrowslen]; exact i.isLt
  have hget : rows.getD i.val [] = rows[i.val] := List.getD_eq_getElem rows [] hi
  have hgetlen : (rows.getD i.val []).length = R := by
    rw [hget]; exact hrowlen _ (List.getElem_mem hi)
  have hmemrow : rows.getD i.val [] ∈ rows := by
    rw [hget]; exact List.getElem_mem hi
  apply List.ext_getElem
  · simp only [rowVals, List.length_ofFn]
    exact hgetlen.symm
  · intro k hk1 hk2
    simp only [rowVals, List.getElem_ofFn]
    simp only [matrixOfRows, ZMod.val_natCast]
    have hk : k < (rows.getD i.val []).length := hk2
    rw [List.getD_eq_getElem _ _ hk]
    rw [Nat.mod_eq_of_lt (hbound _ hmemrow _ (List.getElem_mem hk))]

theorem colVals_matrixOfCols {R : ℕ} (cols : List (List ℕ))
    (hcolslen : cols.length = R) (hcoll : ∀ c ∈ cols, c.length = R)
    (hbound : ∀ c ∈ cols, ∀ x ∈ c, x < p) (j : Fin R) :
    colVals (p := p) (matrixOfCols (p := p) (R := R) cols) j = cols.getD j.val [] := by
  have hj : j.val < cols.length := by rw [hcolslen]; exact j.isLt
  have hget : cols.getD j.val [] = cols[j.val] := List.getD_eq_getElem cols [] hj
  have hgetlen : (cols.getD j.val []).length = R := by
    rw [hget]; exact hcoll _ (List.getElem_mem hj)
  have hmemcol : cols.getD j.val [] ∈ cols := by
    rw [hget]; exact List.getElem_mem hj
  apply List.ext_getElem
  · simp only [colVals, List.length_ofFn]
    exact hgetlen.symm
  · intro k hk1 hk2
    simp only [colVals, List.getElem_ofFn]
    simp only [matrixOfCols, ZMod.val_natCast]
    have hk : k < (cols.getD j.val []).length := hk2
    rw [List.getD_eq_getElem _ _ hk]
    rw [Nat.mod_eq_of_lt (hbound _ hmemcol _ (List.getElem_mem hk))]

theorem eq_matrixOfCols {R : ℕ} [NeZero p] (B : Matrix (Fin R) (Fin R) (ZMod p))
    (cols : List (List ℕ))
    (hcolslen : cols.length = R) (hcoll : ∀ c ∈ cols, c.length = R)
    (hbound : ∀ c ∈ cols, ∀ x ∈ c, x < p)
    (hcol : ∀ j : Fin R, colVals (p := p) B j = cols.getD j.val []) :
    B = matrixOfCols (p := p) (R := R) cols := by
  ext i j
  apply ZMod.val_injective p
  change (B i j).val = ((((cols.getD j.val []).getD i.val 0 : ℕ) : ZMod p)).val
  rw [ZMod.val_natCast]
  have hj : j.val < cols.length := by rw [hcolslen]; exact j.isLt
  have hget : cols.getD j.val [] = cols[j.val] := List.getD_eq_getElem cols [] hj
  have hgetlen : (cols.getD j.val []).length = R := by
    rw [hget]; exact hcoll _ (List.getElem_mem hj)
  have hmemcol : cols.getD j.val [] ∈ cols := by
    rw [hget]; exact List.getElem_mem hj
  have h := congrArg (fun l : List ℕ => l.getD i.val 0) (hcol j)
  have hleft : (B i j).val = (colVals (p := p) B j).getD i.val 0 := by
    unfold colVals
    have hi : i.val < (List.ofFn fun i : Fin R => (B i j).val).length := by
      rw [List.length_ofFn]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rw [hleft, h]
  have hk : i.val < (cols.getD j.val []).length := by rw [hgetlen]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hk]
  rw [Nat.mod_eq_of_lt (hbound _ hmemcol _ (List.getElem_mem hk))]

theorem inverse_of_checks {R : ℕ} [NeZero p] (hp : 1 < p)
    (rows cols : List (List ℕ))
    (hrowslen : rows.length = R)
    (hrowlen : ∀ r ∈ rows, r.length = R)
    (hrowbound : ∀ r ∈ rows, ∀ x ∈ r, x < p)
    (hcolslen : cols.length = R)
    (hcoll : ∀ c ∈ cols, c.length = R)
    (hcolbound : ∀ c ∈ cols, ∀ x ∈ c, x < p)
    (hcheck : ∀ i : Fin R,
      checkCols p i.val (rows.getD i.val []) 0 cols = true) :
    matrixOfRows (p := p) (R := R) rows * matrixOfCols (p := p) (R := R) cols = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  apply ZMod.val_injective p
  have hA := rowVals_matrixOfRows (p := p) (R := R) rows hrowslen hrowlen hrowbound i
  have hB := colVals_matrixOfCols (p := p) (R := R) cols hcolslen hcoll hcolbound j
  have hv := val_sum_mul_fin (p := p) (R := R)
    (a := fun k : Fin R => matrixOfRows (p := p) (R := R) rows i k)
    (b := fun k : Fin R => matrixOfCols (p := p) (R := R) cols k j)
  change ((∑ k : Fin R, matrixOfRows (p := p) (R := R) rows i k *
    matrixOfCols (p := p) (R := R) cols k j).val) = _
  rw [hv]
  change (dotZ (rowVals (p := p) (matrixOfRows (p := p) (R := R) rows) i)
    (colVals (p := p) (matrixOfCols (p := p) (R := R) cols) j)) % p = _
  rw [hA, hB]
  have hjlen : j.val < cols.length := by rw [hcolslen]; exact j.isLt
  have hget := checkCols_get (p := p) i.val (rows.getD i.val []) 0 cols (hcheck i) j.val hjlen
  rw [List.getD_eq_getElem cols [] hjlen, hget]
  have h1 : (1 : ZMod p).val = 1 := @ZMod.val_one p ⟨hp⟩
  have hrhs : (if i = j then (1 : ZMod p) else 0).val =
      if i.val = j.val then 1 else 0 := by
    by_cases hij : i = j
    · simp [hij, h1]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hv, ZMod.val_zero]
  rw [hrhs]
  simp only [Nat.zero_add]

def rowValsRect {R N : ℕ} (A : Matrix (Fin R) (Fin N) (ZMod p)) (i : Fin R) : List ℕ :=
  List.ofFn fun j : Fin N => (A i j).val

def matrixOfRowsRect {R N : ℕ} (rows : List (List ℕ)) : Matrix (Fin R) (Fin N) (ZMod p) :=
  fun i j => (((rows.getD i.val []).getD j.val 0 : ℕ) : ZMod p)

theorem rowValsRect_matrixOfRowsRect {R N : ℕ} (rows : List (List ℕ))
    (hrowslen : rows.length = R) (hrowlen : ∀ r ∈ rows, r.length = N)
    (hbound : ∀ r ∈ rows, ∀ x ∈ r, x < p) (i : Fin R) :
    rowValsRect (p := p) (R := R) (N := N)
        (matrixOfRowsRect (p := p) (R := R) (N := N) rows) i = rows.getD i.val [] := by
  have hi : i.val < rows.length := by rw [hrowslen]; exact i.isLt
  have hget : rows.getD i.val [] = rows[i.val] := List.getD_eq_getElem rows [] hi
  have hgetlen : (rows.getD i.val []).length = N := by
    rw [hget]; exact hrowlen _ (List.getElem_mem hi)
  have hmemrow : rows.getD i.val [] ∈ rows := by
    rw [hget]; exact List.getElem_mem hi
  apply List.ext_getElem
  · simp only [rowValsRect, List.length_ofFn]
    exact hgetlen.symm
  · intro k hk1 hk2
    simp only [rowValsRect, List.getElem_ofFn]
    simp only [matrixOfRowsRect, ZMod.val_natCast]
    have hk : k < (rows.getD i.val []).length := hk2
    rw [List.getD_eq_getElem _ _ hk]
    rw [Nat.mod_eq_of_lt (hbound _ hmemrow _ (List.getElem_mem hk))]

theorem eq_matrixOfRowsRect {R N : ℕ} [NeZero p]
    (A : Matrix (Fin R) (Fin N) (ZMod p)) (rows : List (List ℕ))
    (hrowslen : rows.length = R) (hrowlen : ∀ r ∈ rows, r.length = N)
    (hbound : ∀ r ∈ rows, ∀ x ∈ r, x < p)
    (hrow : ∀ i : Fin R, rowValsRect (p := p) (R := R) (N := N) A i = rows.getD i.val []) :
    A = matrixOfRowsRect (p := p) (R := R) (N := N) rows := by
  ext i j
  apply ZMod.val_injective p
  change (A i j).val = ((((rows.getD i.val []).getD j.val 0 : ℕ) : ZMod p)).val
  rw [ZMod.val_natCast]
  have hi : i.val < rows.length := by rw [hrowslen]; exact i.isLt
  have hget : rows.getD i.val [] = rows[i.val] := List.getD_eq_getElem rows [] hi
  have hgetlen : (rows.getD i.val []).length = N := by
    rw [hget]; exact hrowlen _ (List.getElem_mem hi)
  have hmemrow : rows.getD i.val [] ∈ rows := by
    rw [hget]; exact List.getElem_mem hi
  have h := congrArg (fun l : List ℕ => l.getD j.val 0) (hrow i)
  have hleft : (A i j).val =
      (rowValsRect (p := p) (R := R) (N := N) A i).getD j.val 0 := by
    unfold rowValsRect
    have hj : j.val < (List.ofFn fun j : Fin N => (A i j).val).length := by
      rw [List.length_ofFn]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
  rw [hleft, h]
  have hk : j.val < (rows.getD i.val []).length := by rw [hgetlen]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hk]
  rw [Nat.mod_eq_of_lt (hbound _ hmemrow _ (List.getElem_mem hk))]

theorem mulVec_zero_of_rowChecks [NeZero p] {R N : ℕ}
    (A : Matrix (Fin R) (Fin N) (ZMod p)) (z : Fin N → ZMod p)
    (rows : List (List ℕ)) (v : List ℕ)
    (hrowslen : rows.length = R) (hrowlen : ∀ r ∈ rows, r.length = N)
    (hbound : ∀ r ∈ rows, ∀ x ∈ r, x < p)
    (hA : A = matrixOfRowsRect (p := p) (R := R) (N := N) rows)
    (hv : List.ofFn (fun j : Fin N => (z j).val) = v)
    (hcheck : ∀ i : Fin R, dotZ (rows.getD i.val []) v % p = 0) :
    A *ᵥ z = 0 := by
  rw [hA]
  funext i
  have hval := val_sum_mul_fin (p := p) (R := N)
    (a := fun j : Fin N => matrixOfRowsRect (p := p) (R := R) (N := N) rows i j)
    (b := fun j : Fin N => z j)
  rw [Matrix.mulVec_apply]
  change ((∑ j : Fin N, matrixOfRowsRect (p := p) (R := R) (N := N) rows i j * z j :
    ZMod p)) = 0
  apply ZMod.val_injective p
  rw [ZMod.val_zero, hval]
  change dotZ (rowValsRect (p := p) (R := R) (N := N)
      (matrixOfRowsRect (p := p) (R := R) (N := N) rows) i)
      (List.ofFn fun j : Fin N => (z j).val) % p = 0
  rw [rowValsRect_matrixOfRowsRect (p := p) rows hrowslen hrowlen hbound i, hv, hcheck i]

end GenericModChecks

end
end Conjectures.Erdos.P931.IntegerFastChecks

#print axioms Conjectures.Erdos.P931.IntegerFastChecks.mem_needs_311
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.homogeneousCoverCheck_of_rep
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.rowScale_ne_zero
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.intEntry_mod_eq_rowScale_mul
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.pivot_nonzero_of_scaled
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.kernel_of_scaled
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.scaledEntryNat_sound
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.checkInvChunk_sound
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.checkColTranspose_sound
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.kernel_of_checkKernelVec
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.checkTopList_sound
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.value_eq_evalHomog
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.evalHornerRev_sound
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.exists_nonzero_of_groups
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.evalHomogFrom_one_zero

#print axioms Conjectures.Erdos.P931.IntegerFastChecks.inverse_of_checks
#print axioms Conjectures.Erdos.P931.IntegerFastChecks.mulVec_zero_of_rowChecks
