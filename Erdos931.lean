-- Modified statement syntax from Formal Conjectures (Apache-2.0), see NOTICE.
module
public import Batteries.Util.ExtendedBinder
public import Erdos931.Assembly.P931ProofFromFamilies
public import Erdos931.Integer.IntegerFamilyCovered
public import Erdos931.Triple.GlobalTripleAllCells
public import Erdos931.FourThree.FourThreeSevenSystems434
public import Erdos931.FiveThree.FiveThreeAll
public import Erdos931.Grid.P931FrozenGridWitnessAll
public import Erdos931.Assembly.P931SampleCertificateAssembly

@[expose] public section

open scoped BigOperators
open Conjectures.Erdos.P931

namespace Erdos931

/-- Erdős #931 in the original natural-offset formulation. -/
theorem erdos_931 : ∀ k₁ : ℕ, ∀ k₂ ≥ 3, k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite :=
  P931.UpstreamCurve.erdos931_of_five_families
    IntegerCenteredDispatch.integerFamilyCovered
    tripleInternalSlopeCertificates
    (FourThree.fourThreeAssemblyInput (K := ℂ))
    (fiveThree_all_witnesses (K := ℂ))
    P931.UpstreamCurve.frozenGridWitness_all

end Erdos931

theorem erdos_931 : ∀ k₁ : ℕ, ∀ k₂ ≥ 3, k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite :=
  Erdos931.erdos_931

#check Erdos931.erdos_931
#print axioms Erdos931.erdos_931
#print axioms erdos_931
