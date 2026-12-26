module
public import Erdos931.Assembly.P931ConditionalAssembly

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- Conditional finite-set version of the modern equal-support disjoint
consecutive blocks conjecture. All remaining proof obligations are named
and explicit rather than introduced as axioms. -/
theorem finitePairs_from_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (p : ℕ) [Fact p.Prime]
    (hcut : StrictLengthCutoff) (hint : OrdinaryIntegerCertificateFamily p)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases,FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite := by
  classical
  by_contra hf
  have hInf : {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Infinite := hf
  exact noInfinitePairs_from_certificates k hk hkl _ hInf (fun _ hx=>hx) p
    hcut hint h33 h43 h53 hgrid

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.finitePairs_from_certificates
