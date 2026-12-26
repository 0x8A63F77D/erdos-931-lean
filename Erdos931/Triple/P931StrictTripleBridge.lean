module
public import Erdos931.Geometry.Strict.P931StrictAllWindows
public import Erdos931.Triple.TripleProjective

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.TripleProjective
open Conjectures.Erdos.P931.JetThirdCore
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- An actual infinite family of disjoint three-term blocks would violate
any complete triple-jet certificate family for the full strict slope window.
The original prime-support, pole budgets, and degree-ratio hypotheses
are discharged by the verified arithmetic/projective reduction. -/
theorem noInfiniteTriple_from_certificates [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, k i = 3)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 + (k 0 : ℤ) ≤ x 1)
    (hcells : ∀ z : ℚ, 1 < z → z < 3/2 →
       ∃ gs : List ZJetGroup, tripleZWeightsOK gs ∧
          tripleFiniteRowsOK (gs.map ZJetGroup.toQ) ∧
          ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ)=z → triplePoleOK gs m n) : False := by
  classical
  obtain ⟨g,hnc,_,hp,_,_,hbudget,hpos,hdeg,hratio,_,hhi,_,_⟩ :=
    infinite_integer_pairs_strict_all_windows k (by intro i; rw [hk i])
      (by rw [hk 0,hk 1]) S hS hgood
  let z : ℚ := (pDegree (g 1):ℚ)/(pDegree (g 0):ℚ)
  have hposQ : 0 < (pDegree (g 0):ℚ) := by exact_mod_cast hpos
  have hdegQ : (pDegree (g 0):ℚ) < (pDegree (g 1):ℚ) := by exact_mod_cast hdeg
  have hz1 : 1 < z := by
    dsimp [z]
    rw [lt_div_iff₀ hposQ,one_mul]
    exact hdegQ
  have hz3 : z < 3/2 := by
    rw [hk 0,hk 1] at hhi
    norm_num at hhi
    dsimp [z]
    apply (div_lt_iff₀ hposQ).2
    have h : (2:ℚ)*pDegree (g 1)<3*pDegree (g 0) := by exact_mod_cast hhi
    linarith
  obtain ⟨gs,hw,hrows,hcert⟩ := hcells z hz1 hz3
  have hlabels : (Finset.range 3).image (fun a:ℕ => -(a:ℂ)) = apLabels (0:ℂ) (-1) := by
    rw [show Finset.range 3 = ({0,1,2}:Finset ℕ) by decide]
    ext x
    norm_num [apLabels]
  rw [hk 0,hk 1,hlabels] at hbudget
  apply tripleProjectiveRigidity_from_certificates gs hw hrows (g 0) (g 1)
    (hnc 0) (hnc 1) 0 (-1) 0 (-1) (by norm_num) (by norm_num)
    hp _ z hz1 hz3 hratio hcert
  exact hbudget

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.noInfiniteTriple_from_certificates
