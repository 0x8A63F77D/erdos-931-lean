module
public import Erdos931.Assembly.P931PartialCertificateAssembly
public import Erdos931.Grid.P931FrozenGridWitnessSamples
public import Erdos931.Integer.Ordinary.IntegerOrdinaryPortSample

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

theorem ordinaryIntegerFamily_except_sample
    (h : ∀ k l d : ℕ, 3≤l → l≤k → k≤24 → 2≤d →
      k-1<l*d → (l-1)*d<k → (k,l,d) ≠ (15,4,4) →
      ∀ F G : InfinityPoleMap ℂ, F.poles=∅ → G.poles=∅ →
        (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 →
        G.M=d*F.M → False) : OrdinaryIntegerTheoremFamily := by
  intro k l d hl hlk hk hd hlo hhi F G hF hG hj hD
  by_cases he : (k,l,d)=(15,4,4)
  · have hk' : k=15 := congrArg Prod.fst he
    have hl' : l=4 := congrArg (fun x => x.2.1) he
    have hd' : d=4 := congrArg (fun x => x.2.2) he
    subst k; subst l; subst d
    exact Conjectures.Erdos.P931.IntegerK15L4D4.no_centered F G hF hG hj hD
  · exact h k l d hl hlk hk hd hlo hhi he F G hF hG hj hD

/-- The same finite-set theorem after removing all three independently replayed
general first-order witnesses and the original ordinary integer sample. -/
theorem finitePairs_from_verified_sample_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (hint : ∀ k l d : ℕ, 3≤l → l≤k → k≤24 → 2≤d →
      k-1<l*d → (l-1)*d<k → (k,l,d) ≠ (15,4,4) →
      ∀ F G : InfinityPoleMap ℂ, F.poles=∅ → G.poles=∅ →
        (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 →
        G.M=d*F.M → False)
    (h33 : ∀ z : ℚ, 1 < z → z < 3/2 → z ≠ 7/6 → CertifiedTripleSlope z)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases, c ≠ case1 → c ≠ case11 → c ≠ case12 →
      c ≠ case10 → FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m →
      c ≠ ⟨14,13,1,7/6,3,1,1⟩ → c ≠ ⟨9,9,1,9/8,3,1,1⟩ →
      c ≠ ⟨14,12,13/12,14/11,4,2,1⟩ → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite := by
  apply finitePairs_from_verified_partial_certificates k hk hkl
    (ordinaryIntegerFamily_except_sample hint) h33 h43 h53
  intro n m c hc h1413
  by_cases h9 : c = ⟨9,9,1,9/8,3,1,1⟩
  · subst c
    exact frozenGridWitness_9_9
  by_cases h14 : c = ⟨14,12,13/12,14/11,4,2,1⟩
  · subst c
    exact frozenGridWitness_14_12
  exact hgrid n m c hc h1413 h9 h14

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.finitePairs_from_verified_sample_certificates
