module
public import Erdos931.Assembly.P931GeometryComplete
public import Erdos931.Triple.P931TripleEndpointFamily
public import Erdos931.Geometry.Strict.P931StrictFirstOrderSample1413
public import Erdos931.FiveThree.FiveThreePartialWitnessFour

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- Actual original finite-set statement with the independently certified
3+3 endpoint, four 5+3 cells and one general grid witness removed from the
remaining finite input families. No additional geometric hypothesis. -/
theorem finitePairs_from_verified_partial_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (hint : OrdinaryIntegerTheoremFamily)
    (h33 : ∀ z : ℚ, 1 < z → z < 3/2 → z ≠ 7/6 → CertifiedTripleSlope z)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases, c ≠ case1 → c ≠ case11 → c ≠ case12 →
      c ≠ case10 → FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m →
      c ≠ ⟨14,13,1,7/6,3,1,1⟩ → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite := by
  apply finitePairs_from_verified_geometry_and_certificates k hk hkl hint
    (tripleCertificateFamily_from_except_firstEndpoint h33) h43
    (fiveThree_witness_of_remaining_four h53)
  intro n m c hc
  by_cases he : c = ⟨14,13,1,7/6,3,1,1⟩
  · subst c
    exact frozenGridWitness_14_13
  · exact hgrid n m c hc he

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.finitePairs_from_verified_partial_certificates
