module
public import Erdos931.Curves.P931CurveSufficiency
public import Erdos931.Foundations.P931GeometricBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual reduction to geometric genus zero and at most two poles on an
infinite branch, by the proved official sufficiency estimate. -/

public section
noncomputable section
namespace P931.UpstreamCurve
open P931.UpstreamRadical
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith

theorem infinite_integral_branch_loggenus_nonpositive
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x)
    (hlocus : ∀ x ∈ T, inputK x ∈ locus s.poly) :
    2 * (genus s.Fn : ℝ) - 2 + ((poleUnion (s.χ 0) (s.χ 1)).card : ℝ) ≤ 0 := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  have hproj := true_pairs_infinite_projection k hk T hT hgood
  have hlift : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly :=
    fun x hx => ⟨(hgood x hx).1,hlocus x hx⟩
  have hx := actual_chi_nonconstant s T hlift hproj 0
  have hy := actual_chi_nonconstant s T hlift hproj 1
  by_contra! hlog
  obtain ⟨a,b,H,hH⟩ := shifted_integral_heights_bounded s hx hy hlog
  let U := {x ∈ T | x 0 ≠ a ∧ x 1 ≠ b}
  have ha := finite_fixed_coordinate k (fun i => by have := hk i; omega) 0 1 (by decide) a
  have hb := finite_fixed_coordinate k (fun i => by have := hk i; omega) 1 0 (by decide) b
  have hU : U.Infinite := by
    intro hfin
    apply hT
    apply ((hfin.union ha).union hb).subset
    intro x hx
    by_cases ha' : x 0 = a
    · exact Or.inl (Or.inr ⟨(hgood x hx).1,(hgood x hx).2,ha'⟩)
    by_cases hb' : x 1 = b
    · exact Or.inr ⟨(hgood x hx).1,(hgood x hx).2,hb'⟩
    exact Or.inl (Or.inl ⟨hx,ha',hb'⟩)
  have hprojU := true_pairs_infinite_projection k hk U hU (fun x hx => hgood x hx.1) 0
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp H)
  apply hprojU
  apply (Set.finite_Icc (a-(N:ℤ)) (a+(N:ℤ))).subset
  rintro y ⟨x,hx',rfl⟩
  obtain ⟨P,hP⟩ := actual_lift_input s x (hlift x hx'.1).1 (hlift x hx'.1).2
  have hsum := hH P (x 0) (x 1) (hP 0).1 (hP 1).1 (hP 0).2 (hP 1).2 hx'.2.1 hx'.2.2
  have hu : x 0-a ≠ 0 := sub_ne_zero.mpr hx'.2.1
  have hv : x 1-b ≠ 0 := sub_ne_zero.mpr hx'.2.2
  rw [height_integerK_abs _ hu,height_integerK_abs _ hv] at hsum
  have hv' : (1:ℝ) ≤ ((x 1-b).natAbs : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (show (x 1-b).natAbs ≠ 0 by simpa using hv))
  have hu' : (0:ℝ) < ((x 0-a).natAbs : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (show (x 0-a).natAbs ≠ 0 by simpa using hu))
  have hl : Real.log ((x 0-a).natAbs : ℝ) ≤ H := by
    linarith only [hsum,Real.log_nonneg hv']
  have habs : |x 0-a| ≤ (N:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (((Real.log_le_iff_le_exp hu').mp hl).trans hN)
  have hh := abs_le.mp habs
  change a - (N : ℤ) ≤ x 0 ∧ x 0 ≤ a + (N : ℤ)
  exact ⟨by omega, by omega⟩

theorem infinite_integral_branch_low_genus
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x)
    (hlocus : ∀ x ∈ T, inputK x ∈ locus s.poly) :
    genus s.Fn = 0 ∧ (poleUnion (s.χ 0) (s.χ 1)).card ≤ 2 := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  have hlog := infinite_integral_branch_loggenus_nonpositive k hk s T hT hgood hlocus
  have hx := actual_chi_nonconstant s T
    (fun x hx => ⟨(hgood x hx).1,hlocus x hx⟩)
    (true_pairs_infinite_projection k hk T hT hgood) 0
  obtain ⟨P,hP⟩ := hx.exists_pole
  have hmem : P ∈ poleUnion (s.χ 0) (s.χ 1) := by
    change P ∈ (poles (s.χ 0)).support ∪ (poles (s.χ 1)).support
    have hp : 0 < poles (s.χ 0) P := by simpa only [poles_apply_pos] using hP
    exact Finset.mem_union.mpr (.inl (Finsupp.mem_support_iff.mpr hp.ne'))
  have hpcard : (1:ℝ) ≤ ((poleUnion (s.χ 0) (s.χ 1)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨P,hmem⟩
  have hg : genus s.Fn = 0 := by
    by_contra hn
    have hh : (1:ℝ) ≤ (genus s.Fn : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  refine ⟨hg,?_⟩
  rw [hg] at hlog
  have hle : ((poleUnion (s.χ 0) (s.χ 1)).card : ℝ) ≤ 2 := by linarith
  exact_mod_cast hle

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.infinite_integral_branch_loggenus_nonpositive
#print axioms P931.UpstreamCurve.infinite_integral_branch_low_genus
