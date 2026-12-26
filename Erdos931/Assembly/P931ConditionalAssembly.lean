module
public import Erdos931.Triple.P931StrictTripleBridge
public import Erdos931.FourThree.P931StrictFourThreeBridge
public import Erdos931.FiveThree.P931StrictFiveThreeBridge
public import Erdos931.Grid.P931FrozenGridDispatch
public import Erdos931.Integer.P931IntegerSlopeDispatch

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.GeneralFirstOrder
open Conjectures.Erdos.P931.IntegerCommonProjective
open Conjectures.Erdos.P931.IntegerKernelLift
open Conjectures.Erdos.P931.JetThirdCore
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- The genuinely remaining finite witnesses for the noninteger triple
slope window, separate from the original geometric hypotheses. -/
def TripleCertificateFamily : Prop :=
  ∀ z : ℚ, 1 < z → z < 3/2 →
    ∃ gs : List ZJetGroup, tripleZWeightsOK gs ∧
      tripleFiniteRowsOK (gs.map ZJetGroup.toQ) ∧
      ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ)=z → triplePoleOK gs m n

/-- Remaining single-pole projective finite certificate family.
The complete bipolar integer theorem does not require this input. -/
def OrdinaryIntegerCertificateFamily (p : ℕ) : Prop :=
  ∀ k l d : ℕ, 3≤l → l≤k → k≤24 → 2≤d → k-1<l*d → (l-1)*d<k →
    ∀ a b : ZMod p,a≠0 ∨ b≠0 →
      ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 ∧ sys.value z a b≠0

/-- Actual geometric interface for the remaining Sabatino-free length
cutoff, not a statement treating the conclusion of #931 as a premise. -/
def StrictLengthCutoff : Prop :=
  ∀ (F G : InfinityPoleMap ℂ) (k l : ℕ), 3≤l → l≤k →
      StrictInteriorGeometry F G k l → k≤24

/-- Assemble the verified arithmetic/curve reduction, actual integer
dispatch, all three special cases and full nonspecial slope coverage.
Exactly the unresolved length and finite witness inputs are explicit.
This theorem is conditional, not the final unconditional problem. -/
theorem noInfinitePairs_from_certificates [DecidableEq K]
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (S : Set (Fin 2→ℤ)) (hS : S.Infinite)
    (hgood : ∀ x∈S,(∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1)
    (p : ℕ) [Fact p.Prime]
    (hcut : StrictLengthCutoff) (hint : OrdinaryIntegerCertificateFamily p)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases,FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m → FrozenGridWitness c) : False := by
  classical
  by_cases he3 : k 0=3
  · have he1 : k 1=3 := by have h := hk 1; omega
    have h3 : ∀ i,k i=3 := by
      intro i
      fin_cases i
      · exact he3
      · exact he1
    exact noInfiniteTriple_from_certificates k h3 S hS hgood h33
  obtain ⟨F,G,hgeom⟩ := infinite_integer_pairs_strict_normalized k hk hkl S hS hgood
  have h24 := hcut F G (k 0) (k 1) (hk 1) hkl hgeom
  by_cases hZ : ((G.M:ℚ)/(F.M:ℚ)).den=1
  · apply noStrictInteriorIntegerSlope F G (k 0) (k 1) p (hk 0) (hk 1) hgeom hZ
    intro _ d _ hd hlo hhi
    exact hint (k 0) (k 1) d (hk 1) hkl h24 hd hlo hhi
  · by_cases he4 : k 0=4 ∧ k 1=3
    · have hgeom4 : StrictInteriorGeometry F G 4 3 := by
        simpa only [he4.1,he4.2] using hgeom
      have hM : 0<(F.M:ℤ) := by exact_mod_cast F.M_pos
      have hd : (F.M:ℤ)<G.M := by exact_mod_cast hgeom4.strictDegree
      have hhi : (G.M:ℤ)<2*F.M := by
        have h := hgeom4.upperWindow
        norm_num at h
        omega
      exact strictInterior_fourThree F G hgeom4 (h43 F.M G.M hM hd hhi)
    · by_cases he5 : k 0=5 ∧ k 1=3
      · have hgeom5 : StrictInteriorGeometry F G 5 3 := by
          simpa only [he5.1,he5.2] using hgeom
        have htwo : (G.M:ℚ)/(F.M:ℚ)≠2 := by
          intro h
          apply hZ
          rw [h]; decide
        exact strictInterior_fiveThree F G hgeom5 htwo h53
      · have hs : k 1≠3 ∨ 6≤k 0 := by omega
        exact strictInterior_frozenGrid_exclusion F G (k 0) (k 1) (hk 1) hkl h24 hs
          hgeom hZ (hgrid (k 0) (k 1))

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.noInfinitePairs_from_certificates
