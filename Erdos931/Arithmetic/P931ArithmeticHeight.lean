module
public import Erdos931.Arithmetic.P931ArithmeticPullback
public import Erdos931.Arithmetic.P931ArithmeticSupport

public section
noncomputable section
namespace P931.UpstreamRadical
open Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-- Genuine fixed consecutive blocks sharing prime support, one of whose
products is charged to the radical. Either block j can be chosen. The
exceptional equation is already in the original input variables. -/
theorem official_marked_pullback_bound (k : Fin 2 → ℕ) (m : ∀ i, MarkedModel (k i))
    (η : ℝ) (hη : 0 < η) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ ∃ C : ℝ,
      ∀ x : Fin 2 → ℤ, MvPolynomial.aeval (fun i => (x i : ℚ)) P ≠ 0 →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 0) →
        (∀ i, (m i).R.eval (x i : ℚ) ≠ 1) →
        SharedBlockSupport k x →
        ∀ j : Fin 2,
          (1 - η) * (∑ i, height ((m i).R.eval (x i : ℚ))) ≤
            Real.log ((jointSupportProduct k m x j).natAbs : ℝ) + C * cost 1 ℚ := by
  obtain ⟨P,hP,C,hC⟩ := official_primeSum_bound (Fin 2) η hη
  refine ⟨polynomialPullback (fun i => (m i).R) P,
    polynomialPullback_ne_zero _ (fun i => (m i).R_pos) P hP, C, ?_⟩
  intro x hx h0 h1 hs j
  rw [polynomialPullback_eval] at hx
  have hn := jointSupportProduct_ne_zero k m x j h0 h1
  have h := hC (fun i => (m i).R.eval (x i : ℚ)) hx h0 h1
    (jointSupportProduct k m x j).natAbs.primeFactors
    (jointSupportProduct_controls k m x j hs hn)
  exact h.trans (add_le_add (primeSum_le_log _ (by simpa using hn)) le_rfl)

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.official_marked_pullback_bound
