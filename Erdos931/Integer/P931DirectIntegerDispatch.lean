module
public import Erdos931.Geometry.Strict.P931StrictLengthDispatch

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

/-- Direct verified no_centered theorem family, compatible with a combination of
different finite projective tests (including multi-system and non-modular tests).
No common modulus is imposed. -/
def OrdinaryIntegerTheoremFamily : Prop :=
  ∀ k l d : ℕ, 3≤l → l≤k → k≤24 → 2≤d → k-1<l*d → (l-1)*d<k →
    ∀ F G : InfinityPoleMap ℂ, F.poles=∅ → G.poles=∅ →
      (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 →
      G.M=d*F.M → False

theorem noStrictInteriorIntegerSlope_of_ordinary
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : 3≤l) (hlk : l≤k) (hk24 : k≤24)
    (hgeom : StrictInteriorGeometry F G k l)
    (hint : ((G.M:ℚ)/(F.M:ℚ)).den=1) (hOrd : OrdinaryIntegerTheoremFamily) :
    False := by
  obtain ⟨d,hm,hd,hlo,hhi,_⟩ := strictInterior_integerSlope_params F G k l hl hgeom hint
  by_cases hQ : F.Q=0
  · have hF : F.poles=∅ := by
      simp [InfinityPoleMap.poles,hgeom.denominatorF,hQ]
    have hG : G.poles=∅ := hgeom.samePoles.symm.trans hF
    have hk' : comparableCenterGrid k=centeredLabels (K:=ℂ) k :=
      StrictInteriorGeometry.centeredLabels_eq k (by omega)
    have hl' : comparableCenterGrid l=centeredLabels (K:=ℂ) l :=
      StrictInteriorGeometry.centeredLabels_eq l (by omega)
    have he := hgeom.exceptional_subset F G k l
    rw [hk',hl'] at he
    have hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 :=
      (Finset.card_le_card he).trans (by simp)
    exact hOrd k l d hl hlk hk24 hd hlo hhi F G hF hG hj hm
  · exact noStrictInteriorIntegerBipolar F G k l d (by omega) hl hd hgeom hQ hm

/-- Whole arithmetic reduction and all strict slopes, consuming actual
single-pole no_centered theorems directly. -/
theorem noInfinitePairs_from_direct_certificates [DecidableEq K]
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (S : Set (Fin 2→ℤ)) (hS : S.Infinite)
    (hgood : ∀ x∈S,(∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1)
    (hcut : StrictLengthCutoff) (hint : OrdinaryIntegerTheoremFamily)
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
  · exact noStrictInteriorIntegerSlope_of_ordinary F G (k 0) (k 1)
      (hk 1) hkl h24 hgeom hZ hint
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

theorem finitePairs_from_disk_and_direct_certificates
    (k : Fin 2→ℕ) (hk : ∀ i,3≤k i) (hkl : k 1≤k 0)
    (hd : StrictUniformDiskInput) (hint : OrdinaryIntegerTheoremFamily)
    (h33 : TripleCertificateFamily)
    (h43 : ∀ M D : ℤ,0<M → M<D → D<2*M → SevenSystems (K:=ℂ) M D)
    (h53 : ∀ c∈fiveThreeCases,FiveThreeWitness ℂ c)
    (hgrid : ∀ n m c,c∈frozenGridCells n m → FrozenGridWitness c) :
    {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Finite := by
  classical
  by_contra hf
  have hInf : {x : Fin 2→ℤ | (∀ i,1≤x i) ∧ SharedBlockSupport k x ∧ x 0+(k 0:ℤ)≤x 1}.Infinite := hf
  exact noInfinitePairs_from_direct_certificates k hk hkl _ hInf (fun _ hx=>hx)
    (strictLengthCutoff_from_disk hd) hint h33 h43 h53 hgrid
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.noStrictInteriorIntegerSlope_of_ordinary
#print axioms P931.UpstreamCurve.noInfinitePairs_from_direct_certificates
#print axioms P931.UpstreamCurve.finitePairs_from_disk_and_direct_certificates
