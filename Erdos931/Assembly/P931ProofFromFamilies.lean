module
public import Erdos931.Assembly.P931GeometryComplete
public import Erdos931.Assembly.OffsetEquivalence

@[expose] public section

namespace P931.UpstreamCurve
open Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open P931.UpstreamRadical P931.ChallengeContract

/-- The original offset statement, parametrized by the five certificate families. -/
theorem erdos931_of_five_families
    (hint : OrdinaryIntegerTheoremFamily)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ, 0 < M → M < D → D < 2 * M → SevenSystems (K := ℂ) M D)
    (h53 : ∀ c ∈ fiveThreeCases, FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c, c ∈ frozenGridCells n m → FrozenGridWitness c) :
    ∀ k l : ℕ, 3 ≤ l → l ≤ k →
      { (a, b) : ℕ × ℕ | a + k ≤ b ∧
        (∏ i ∈ Finset.Icc 1 k, (a + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 l, (b + j)).primeFactors }.Finite := by
  intro k l hl hkl
  apply (finite_offsets_iff consecutiveBlock consecutiveBlock_eq k l).2
  have hk : ∀ i, 3 ≤ P931.ChallengeContract.pair k l i := by
    intro i
    fin_cases i
    · exact hl.trans hkl
    · exact hl
  exact finitePairs_from_verified_geometry_and_certificates
    (P931.ChallengeContract.pair k l) hk hkl hint h33 h43 h53 hgrid

end P931.UpstreamCurve

#check P931.UpstreamCurve.erdos931_of_five_families
#print axioms P931.UpstreamCurve.erdos931_of_five_families
