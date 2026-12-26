module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.FourThree.FourThreeProjective

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport

theorem strictInterior_fourThree (F G : InfinityPoleMap ℂ)
    (hgeom : StrictInteriorGeometry F G 4 3)
    (systems : SevenSystems (K:=ℂ) F.M G.M) : False := by
  classical
  have h4 : comparableCenterGrid 4 = FourThree.early (K:=ℂ) := by
    rw [StrictInteriorGeometry.centeredLabels_eq 4 (by decide)]
    rw [show Finset.range 4 = ({0,1,2,3}:Finset ℕ) by decide]
    ext x
    norm_num [FourThree.early]
  have h3 : comparableCenterGrid 3 = FourThree.late (K:=ℂ) := by
    rw [StrictInteriorGeometry.centeredLabels_eq 3 (by decide)]
    rw [show Finset.range 3 = ({0,1,2}:Finset ℕ) by decide]
    ext x
    norm_num [FourThree.late]
  have he := hgeom.exceptional_subset F G 4 3
  rw [h4,h3] at he
  have hj : (FourThree.exceptional F G).card≤1 := (Finset.card_le_card he).trans (by simp)
  have close {n A B : ℕ} (w : ActualWitness (K:=ℂ) F.M G.M n A B) : False := by
    obtain ⟨s,w,l,c,hn,hc,ht,hw⟩ := w
    exact FourThree.slopeCriterion F G hgeom.samePoles hj
      (hgeom.infinity_ratio F G 4 3) (hgeom.finite_ratio F G 4 3) A B s w l c hn hc ht hw
  have hlt : (F.M:ℤ)<G.M := by exact_mod_cast hgeom.strictDegree
  have hhi : (G.M:ℤ)<2*F.M := by
    have h := hgeom.upperWindow
    norm_num at h
    omega
  rcases FourThree.cover hlt hhi with h1|h2|h3|h4|h5|h6|h7
  · exact close (systems.first h1.1)
  · exact close (systems.second h2.1)
  · exact close (systems.third h3.1 h3.2.1)
  · exact close (systems.fourth h4.1)
  · exact close (systems.fifth h5.1 h5.2.1)
  · exact close (systems.sixth h6.1)
  · exact close (systems.seventh h7.1)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_fourThree
