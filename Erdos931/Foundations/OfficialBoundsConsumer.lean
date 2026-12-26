module
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
public import Erdos931.Arithmetic.P931JointRadicalMean

public section
noncomputable section

namespace P931.UpstreamRadical
open NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem official_primeSum_bound (ι : Type) [Fintype ι] (η : ℝ) (hη : 0 < η) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧ ∃ C : ℝ,
      ∀ z : ι → ℚ, MvPolynomial.aeval z P ≠ 0 →
        (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
        ∀ s : Finset ℕ,
          (∀ v : FinPlace ℚ, v.resPrime.val ∉ s → jointRad z (Place.fin v) = 0) →
          (1 - η) * (∑ i, height (z i)) ≤
            (∑ p ∈ s, Real.log (p : ℝ)) + C * cost 1 ℚ :=
  consume_jointRadicalBound
    OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound ι η hη

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.official_primeSum_bound
