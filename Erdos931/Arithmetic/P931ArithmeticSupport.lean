module
public import Erdos931.Foundations.OfficialBoundsConsumer
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

/-! Actual Fin 2 consecutive-block prime support comparison and the
exceptional-polynomial bound. The height theorem is imported as a proved
upstream theorem, not assumed. Either block can supply the shared prime
support, so it is charged only once. -/

public section
noncomputable section

namespace P931.UpstreamRadical
open Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

@[expose] def consecutiveBlock (k : ℕ) (x : ℤ) : ℤ := (intU k).eval x

theorem consecutiveBlock_eq (k : ℕ) (x : ℤ) :
    consecutiveBlock k x = ∏ i ∈ Finset.range k, (x + (i : ℤ)) := by
  have h := eval_U_eq_intU k x
  rw [P931.UpstreamBelyi.U_eq, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    P931.UpstreamBelyi.label, sub_neg_eq_add] at h
  unfold consecutiveBlock
  exact_mod_cast h.symm

@[expose] def SharedBlockSupport (k : Fin 2 → ℕ) (x : Fin 2 → ℤ) : Prop :=
  ∀ i j : Fin 2, ∀ p : ℕ, p.Prime →
      (((p : ℤ) ∣ consecutiveBlock (k i) (x i)) ↔
        ((p : ℤ) ∣ consecutiveBlock (k j) (x j)))

theorem MarkedModel.block_residual_nonzero {k : ℕ} (m : MarkedModel k) (x : ℤ)
    (h0 : m.R.eval (x : ℚ) ≠ 0) (h1 : m.R.eval (x : ℚ) ≠ 1) :
    consecutiveBlock k x ≠ 0 ∧ m.vModel.numerator.eval x ≠ 0 := by
  have he : m.E.eval (x : ℚ) ≠ 0 := by
    intro hz
    have hh := congrArg (Polynomial.eval (x : ℚ)) m.identity
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hz,
      mul_zero] at hh
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1) hh
  rw [m.factorization, Polynomial.eval_mul, eval_U_eq_intU] at he
  refine ⟨?_, ?_⟩
  · intro hz
    apply he
    change (intU k).eval x = 0 at hz
    rw [hz, Int.cast_zero, zero_mul]
  · intro hz
    have hh := m.vModel.eval_mul x
    rw [hz, Int.cast_zero] at hh
    have hv : m.V.eval (x : ℚ) = 0 :=
      (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast m.vModel.scale_ne)
    exact he (by rw [hv, mul_zero])

@[expose] def jointSupportProduct (k : Fin 2 → ℕ) (m : ∀ i, MarkedModel (k i)) (x : Fin 2 → ℤ)
    (j : Fin 2) : ℤ :=
  (m 0).badScale * (m 1).badScale * consecutiveBlock (k j) (x j) *
    (m 0).vModel.numerator.eval (x 0) * (m 1).vModel.numerator.eval (x 1)

theorem jointSupportProduct_ne_zero (k : Fin 2 → ℕ) (m : ∀ i, MarkedModel (k i))
    (x : Fin 2 → ℤ) (j : Fin 2)
    (h0 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 0)
    (h1 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 1) :
    jointSupportProduct k m x j ≠ 0 := by
  unfold jointSupportProduct
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (m 0).badScale_ne (m 1).badScale_ne)
    ((m j).block_residual_nonzero (x j) (h0 j) (h1 j)).1)
    ((m 0).block_residual_nonzero (x 0) (h0 0) (h1 0)).2)
    ((m 1).block_residual_nonzero (x 1) (h0 1) (h1 1)).2

theorem jointSupportProduct_controls (k : Fin 2 → ℕ) (m : ∀ i, MarkedModel (k i))
    (x : Fin 2 → ℤ) (j : Fin 2)
    (hshared : SharedBlockSupport k x) (hprod : jointSupportProduct k m x j ≠ 0)
    (v : FinPlace ℚ) (hv : v.resPrime.val ∉ (jointSupportProduct k m x j).natAbs.primeFactors) :
    jointRad (fun i => (m i).R.eval (x i : ℚ)) (Place.fin v) = 0 := by
  have hnot : ¬ (v.resPrime.val : ℤ) ∣ jointSupportProduct k m x j := by
    intro hd
    exact hv (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, Int.natCast_dvd.mp hd,
      by simpa using hprod⟩)
  unfold jointSupportProduct at hnot
  have hs0 : ¬ (v.resPrime.val : ℤ) ∣ (m 0).badScale := fun h =>
    hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _) _) _)
  have hs1 : ¬ (v.resPrime.val : ℤ) ∣ (m 1).badScale := fun h =>
    hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _) _) _)
  have hu : ¬ (v.resPrime.val : ℤ) ∣ consecutiveBlock (k j) (x j) := fun h =>
    hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hv0 : ¬ (v.resPrime.val : ℤ) ∣ (m 0).vModel.numerator.eval (x 0) := fun h =>
    hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hv1 : ¬ (v.resPrime.val : ℤ) ∣ (m 1).vModel.numerator.eval (x 1) := fun h =>
    hnot (dvd_mul_of_dvd_right h _)
  apply jointRad_zero_of_good k m x v
  intro i
  have hui : ¬ (v.resPrime.val : ℤ) ∣ (intU (k i)).eval (x i) :=
    fun h => hu ((hshared i j v.resPrime.val v.resPrime.property).mp h)
  fin_cases i
  · exact ⟨hs0,hui,hv0⟩
  · exact ⟨hs1,hui,hv1⟩

theorem primeSum_le_log (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  have hprod : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have hle : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast hprod) (by exact_mod_cast hle)

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.consecutiveBlock_eq
#print axioms P931.UpstreamRadical.MarkedModel.block_residual_nonzero
#print axioms P931.UpstreamRadical.jointSupportProduct_controls
#print axioms P931.UpstreamRadical.primeSum_le_log
