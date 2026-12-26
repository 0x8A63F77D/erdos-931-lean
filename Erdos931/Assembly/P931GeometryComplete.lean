module
public import Erdos931.Geometry.Strict.P931StrictUniformDiskInput
public import Erdos931.Integer.P931DirectIntegerDispatch

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- Original normalized geometry, without any extra disk, Nagura, Sabatino,
degree-cutoff or rank hypotheses. -/
theorem strictLengthCutoff_complete : StrictLengthCutoff :=
  strictLengthCutoff_from_disk strictUniformDiskInput

/-- The modern equal-support disjoint consecutive-block finite-set conclusion.
All analytic/arithmetic-geometric reduction and the length cutoff are checked;
the only remaining inputs are five actual finite certificate families. -/
theorem finitePairs_from_verified_geometry_and_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (hint : OrdinaryIntegerTheoremFamily)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases,FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite :=
  finitePairs_from_disk_and_direct_certificates k hk hkl strictUniformDiskInput
    hint h33 h43 h53 hgrid

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictLengthCutoff_complete
#print axioms P931.UpstreamCurve.finitePairs_from_verified_geometry_and_certificates
