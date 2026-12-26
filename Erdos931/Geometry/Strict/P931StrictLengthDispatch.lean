module
public import Erdos931.Geometry.Strict.P931StrictLengthPartial
public import Erdos931.Geometry.Strict.P931StrictEvenLateComplete
public import Erdos931.Foundations.P931ConditionalFinite

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
open Conjectures.Erdos.P931.ProjectiveTransport
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- Exact common disk assertion still to be discharged. All length-cutoff
arguments below are otherwise actual, and consume neither Sabatino nor Nagura.
The interface is intentionally on the normalized geometry. -/
def StrictUniformDiskInput : Prop :=
  ∀ (F G : InfinityPoleMap ℂ) (k l : ℕ), 3≤l → l≤k →
    StrictInteriorGeometry F G k l → strictSmallPrimeDiskInequality k l F.M G.M

theorem strictInterior_length_bound_from_disk
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : 3≤l) (hlk : l≤k)
    (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : k≤24 := by
  by_cases h6 : l=6
  · exact strictInterior_lateEven_bound F G k l (Or.inl h6) hgeom hDisk
  by_cases h8 : l=8
  · exact strictInterior_lateEven_bound F G k l (Or.inr h8) hgeom hDisk
  exact strictInterior_length_bound_except_even68 F G k l hl hlk h6 h8 hgeom hDisk

theorem strictLengthCutoff_from_disk (hd : StrictUniformDiskInput) : StrictLengthCutoff := by
  intro F G k l hl hlk hgeom
  exact strictInterior_length_bound_from_disk F G k l hl hlk hgeom (hd F G k l hl hlk hgeom)

/-- The full original finite-set conclusion with the exact residual disk
interface and five finite certificate families. No lengths or slopes are assumed
away. This remains conditional until those six inputs are discharged. -/
theorem finitePairs_from_disk_and_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (p : ℕ) [Fact p.Prime]
    (hd : StrictUniformDiskInput) (hint : OrdinaryIntegerCertificateFamily p)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases,FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite :=
  finitePairs_from_certificates k hk hkl p (strictLengthCutoff_from_disk hd)
    hint h33 h43 h53 hgrid

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_length_bound_from_disk
#print axioms P931.UpstreamCurve.strictLengthCutoff_from_disk
#print axioms P931.UpstreamCurve.finitePairs_from_disk_and_certificates
