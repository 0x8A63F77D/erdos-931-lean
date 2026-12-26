module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Integer.Ordinary.IntegerOrdinaryPortSample

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
open Conjectures.Erdos.P931.IntegerCommonProjective
open Conjectures.Erdos.P931.IntegerKernelLift

/-- The actual normalized strict-interior geometry discharges every
geometric input to the single-pole integer projective test. -/
theorem strictInterior_integer_ordinary
    (F G : InfinityPoleMap ℂ) (k l d p : ℕ) [Fact p.Prime]
    (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hgeom : StrictInteriorGeometry F G k l) (hQ : F.Q=0)
    (hd : 0<d) (hD : G.M=d*F.M) (hsize : d+1<k)
    (hcheck : ∀ a b : ZMod p,a≠0 ∨ b≠0 →
      ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 ∧ sys.value z a b≠0) : False := by
  classical
  have hF : F.poles=∅ := by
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
  exact no_centered_of_projective_exclusion k l d p F G hF hG hj hd hD hsize hcheck

theorem noStrictInteger15_4_4 (F G : InfinityPoleMap ℂ)
    (hgeom : StrictInteriorGeometry F G 15 4) (hQ : F.Q=0)
    (hD : G.M=4*F.M) : False := by
  let _ : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
  exact strictInterior_integer_ordinary F G 15 4 4 1009
    (by decide) (by decide) hgeom hQ (by decide) hD (by decide)
    Conjectures.Erdos.P931.IntegerK15L4D4.projective_covered

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_integer_ordinary
#print axioms P931.UpstreamCurve.noStrictInteger15_4_4
