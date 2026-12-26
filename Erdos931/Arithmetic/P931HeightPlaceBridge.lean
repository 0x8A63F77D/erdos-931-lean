module

public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Rational polynomial denominator and normalized place interfaces for the
upstream joint-radical bound. All valuations and heights are the actual
upstream types, not formal stand-ins. -/

public section
noncomputable section

namespace P931.UpstreamRadical

open Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith

/-- A rational polynomial with fixed integral numerator and nonzero scale. -/
structure IntegralModel (f : ℚ[X]) where
  numerator : ℤ[X]
  scale : ℤ
  scale_ne : scale ≠ 0
  map_eq : numerator.map (algebraMap ℤ ℚ) = scale • f

theorem integralModel_exists (f : ℚ[X]) : Nonempty (IntegralModel f) := by
  obtain ⟨b, hb, heq⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors ℤ) f
  exact ⟨⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) f, b,
    nonZeroDivisors.ne_zero hb, heq⟩⟩

theorem IntegralModel.eval_mul {f : ℚ[X]} (m : IntegralModel f) (x : ℤ) :
    ((m.numerator.eval x : ℤ) : ℚ) = (m.scale : ℚ) * f.eval (x : ℚ) := by
  have h := congrArg (Polynomial.eval (algebraMap ℤ ℚ x)) m.map_eq
  rw [Polynomial.eval_map_apply, Polynomial.eval_smul, zsmul_eq_mul] at h
  simpa using h

theorem IntegralModel.degree_eq {f : ℚ[X]} (m : IntegralModel f) :
    m.numerator.natDegree = f.natDegree := by
  have hi : Function.Injective (algebraMap ℤ ℚ) := FaithfulSMul.algebraMap_injective ℤ ℚ
  calc
    m.numerator.natDegree = (m.numerator.map (algebraMap ℤ ℚ)).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective hi _).symm
    _ = f.natDegree := by rw [m.map_eq, Polynomial.natDegree_smul _ m.scale_ne]

/-- The finite-place unit criterion for an integer, with its underlying prime
rather than an abstract ideal. -/
theorem int_abv_eq_one_iff (v : FinPlace ℚ) (a : ℤ) :
    v.abv (a : ℚ) = 1 ↔ ¬ (v.resPrime.val : ℤ) ∣ a := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast, v.intCast_mem]
    using v.abv_eq_one_iff (a : 𝓞 ℚ)

theorem int_abv_le_one (v : FinPlace ℚ) (a : ℤ) :
    v.abv (a : ℚ) ≤ 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast]
    using v.abv_le_one (a : 𝓞 ℚ)

/-- Away from the fixed scale, the absolute value of an evaluated rational
polynomial is exactly that of its integral numerator. -/
theorem IntegralModel.abv_eval_eq {f : ℚ[X]} (m : IntegralModel f)
    (v : FinPlace ℚ) (x : ℤ) (hs : ¬ (v.resPrime.val : ℤ) ∣ m.scale) :
    v.abv (f.eval (x : ℚ)) = v.abv ((m.numerator.eval x : ℤ) : ℚ) := by
  have hscale : v.abv (m.scale : ℚ) = 1 :=
    (int_abv_eq_one_iff v m.scale).mpr hs
  have h : v.abv ((m.numerator.eval x : ℤ) : ℚ) =
      v.abv ((m.scale : ℚ) * f.eval (x : ℚ)) :=
    congrArg (fun z : ℚ => v.abv z) (m.eval_mul x)
  rw [map_mul, hscale, one_mul] at h
  exact h.symm

theorem IntegralModel.abv_eval_le_one {f : ℚ[X]} (m : IntegralModel f)
    (v : FinPlace ℚ) (x : ℤ) (hs : ¬ (v.resPrime.val : ℤ) ∣ m.scale) :
    v.abv (f.eval (x : ℚ)) ≤ 1 := by
  calc
    v.abv (f.eval (x : ℚ)) = v.abv ((m.numerator.eval x : ℤ) : ℚ) :=
      m.abv_eval_eq v x hs
    _ ≤ 1 := int_abv_le_one v (m.numerator.eval x)

theorem IntegralModel.abv_eval_eq_one_iff {f : ℚ[X]} (m : IntegralModel f)
    (v : FinPlace ℚ) (x : ℤ) (hs : ¬ (v.resPrime.val : ℤ) ∣ m.scale) :
    v.abv (f.eval (x : ℚ)) = 1 ↔ ¬ (v.resPrime.val : ℤ) ∣ m.numerator.eval x := by
  calc
    v.abv (f.eval (x : ℚ)) = 1 ↔ v.abv ((m.numerator.eval x : ℤ) : ℚ) = 1 := by
      rw [m.abv_eval_eq v x hs]
    _ ↔ ¬ (v.resPrime.val : ℤ) ∣ m.numerator.eval x :=
      int_abv_eq_one_iff v (m.numerator.eval x)


end P931.UpstreamRadical

#print axioms P931.UpstreamRadical.integralModel_exists
#print axioms P931.UpstreamRadical.IntegralModel.degree_eq
#print axioms P931.UpstreamRadical.int_abv_eq_one_iff
#print axioms P931.UpstreamRadical.IntegralModel.abv_eval_eq_one_iff
