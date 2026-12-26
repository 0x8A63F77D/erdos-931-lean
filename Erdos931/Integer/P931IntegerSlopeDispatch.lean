module
public import Erdos931.Integer.Ordinary.P931IntegerOrdinaryBridge
public import Erdos931.Integer.P931IntegerBipolarComplete

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Matrix Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
open Conjectures.Erdos.P931.IntegerCommonProjective
open Conjectures.Erdos.P931.IntegerKernelLift

/-- Integer rational slope in the actual strict interior yields a positive
integer quotient with both strict degree-window inequalities. -/
theorem strictInterior_integerSlope_params
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : 3≤l)
    (hgeom : StrictInteriorGeometry F G k l)
    (hint : ((G.M:ℚ)/(F.M:ℚ)).den=1) :
    ∃ d : ℕ, G.M=d*F.M ∧ 2≤d ∧ k-1<l*d ∧ (l-1)*d<k ∧ d+1<k := by
  obtain ⟨d,hd⟩ := (Rat.den_div_natCast_eq_one_iff G.M F.M F.M_pos.ne').mp hint
  have hm : G.M=d*F.M := hd.trans (mul_comm _ _)
  have hdp : 2≤d := by
    have hs := hgeom.strictDegree
    rw [hm] at hs
    have h := Nat.lt_of_mul_lt_mul_right (show 1*F.M<d*F.M by simpa using hs)
    omega
  have hlo := hgeom.lowerWindow
  rw [hm,← Nat.mul_assoc] at hlo
  have hlo' := Nat.lt_of_mul_lt_mul_right hlo
  have hhi := hgeom.upperWindow
  rw [hm,← Nat.mul_assoc] at hhi
  have hhi' := Nat.lt_of_mul_lt_mul_right hhi
  have htw : 2*d<k := (Nat.mul_le_mul_right d (show 2≤l-1 by omega)).trans_lt hhi'
  exact ⟨d,hm,hdp,hlo',hhi',by omega⟩

/-- The only certificate premise in integer-slope exclusion concerns the
single-pole realized triple. The bipolar case is excluded analytically. -/
theorem noStrictInteriorIntegerSlope
    (F G : InfinityPoleMap ℂ) (k l p : ℕ) [Fact p.Prime]
    (hk : 3≤k) (hl : 3≤l)
    (hgeom : StrictInteriorGeometry F G k l)
    (hint : ((G.M:ℚ)/(F.M:ℚ)).den=1)
    (hcheck : F.Q=0 → ∀ d : ℕ, G.M=d*F.M → 2≤d → k-1<l*d → (l-1)*d<k →
      ∀ a b : ZMod p,a≠0 ∨ b≠0 →
      ∃ (sys : MonomialSystem k l d p) (z : Fin sys.N→ZMod p),
        reduceMat p sys.U *ᵥ z=0 ∧ sys.value z a b≠0) : False := by
  obtain ⟨d,hm,hd,hlo,hhi,hs⟩ := strictInterior_integerSlope_params F G k l hl hgeom hint
  by_cases hq : F.Q=0
  · exact strictInterior_integer_ordinary F G k l d p hk hl hgeom hq (by omega) hm hs
      (hcheck hq d hm hd hlo hhi)
  · exact noStrictInteriorIntegerBipolar F G k l d hk hl hd hgeom hq hm

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_integerSlope_params
#print axioms P931.UpstreamCurve.noStrictInteriorIntegerSlope
