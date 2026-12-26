module
public import Erdos931.Geometry.Strict.StrictOddLinearTwisted

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Multiplying the projection variable by a nonzero coefficient
from the actual coefficient field preserves absence of low relations. -/
theorem strictOddNoProjection_scale (q : ℕ) (F R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (c : RatFunc K) (hc : c≠0)
    (h : strictOddNoProjection q F R hF) :
    strictOddNoProjection q F (strictFactorCoeffEval F hF c*R) hF := by
  intro P hP hd hn
  let Q := P.comp (C c*X)
  have hQ : Q≠0 := by
    intro hz
    apply hP
    ext n
    have he := congrArg (fun P : (RatFunc K)[X]=>P.coeff n) hz
    rw [show Q=P.comp (C c*X) from rfl,comp_C_mul_X_coeff,coeff_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hc)
  have hQd : Q.natDegree≤2*q := by
    unfold Q
    rw [natDegree_comp,natDegree_C_mul hc,natDegree_X,mul_one]
    exact hd
  apply h Q hQ hQd
  unfold Q
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
  exact hn

theorem strictOddNoProjection_twist [DecidableEq K] (k l q : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (h : strictOddNoProjection q F (strictAPRationalRatio k l F G) hF) :
    strictOddNoProjection q F (strictTwistedActualRatio k l F G) hF := by
  let c := algebraMap K[X] (RatFunc K) ((strictAPRootPoly k : K[X]))
  have hc : c≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (strictAPRootPoly_monic k).ne_zero
  have hh := strictOddNoProjection_scale q F _ hF c⁻¹ (inv_ne_zero hc) h
  have he : strictFactorCoeffEval F hF c=aeval F (strictAPRootPoly k) := strictEarlyCoeff_eval F hF _
  rwa [map_inv₀,he,mul_comm,← div_eq_mul_inv] at hh

/-- Any irreducible factor vanishing on the actual W=G² relation must
have positive W degree when low-pure-T relations are excluded. -/
theorem strictOddFactor_positive (q : ℕ) (F G R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hNo : strictOddNoProjection q F R hF)
    (A : StrictFactorRing K) (hA : A≠0) (hd : A.natDegree≤q)
    (hv : strictFactorEval F G R hF A=0) : 0<strictFactorYDegree A := by
  by_contra! hn
  let P := A.map (evalRingHom (0:RatFunc K))
  have he : A=P.map C := by
    ext s v
    rw [coeff_map,coeff_map]
    have hc := (strictFactorYDegree_le_iff A 0).mp hn s
    rw [eq_C_of_natDegree_le_zero hc]
    simp
  have hP : P≠0 := by intro hz; exact hA (by rw [he,hz,Polynomial.map_zero])
  have hPd : P.natDegree≤2*q := natDegree_map_le.trans (hd.trans (by omega))
  apply hNo _ hP hPd
  rw [he] at hv
  unfold strictFactorEval at hv
  change eval₂ (eval₂RingHom (strictFactorCoeffEval F hF) G) R (P.map C)=0 at hv
  rw [eval₂_map] at hv
  have hc : (eval₂RingHom (strictFactorCoeffEval F hF) G).comp C=strictFactorCoeffEval F hF := by
    ext a; simp
  rwa [hc] at hv

theorem strictOddW_cross_mul (A B U V : (RatFunc K)[X]) (h : A*V=U*B) :
    strictOddW A B*Bivariate.swap (C V)=strictOddW U V*Bivariate.swap (C B) := by
  unfold strictOddW
  rw [← map_mul,← map_mul]
  apply congrArg Bivariate.swap
  rw [add_mul,add_mul,← C_mul,← C_mul,h]
  ring

/-- Actual proportionality implies a common irreducible divisor of
the W-linear rows, by cross multiplication, not by arbitrary
resultants or assumed factor dimension. -/
theorem strictOddW_common (q : ℕ) (F G R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hNo : strictOddNoProjection q F R hF)
    (p r : StrictShiftIndex q 3→RatFunc K)
    (hp : strictOddW (strictOddPair 0 p) (strictOddPair 2 p)≠0)
    (hvp : strictFactorEval F G R hF (strictOddW (strictOddPair 0 p) (strictOddPair 2 p))=0)
    (hvr : strictFactorEval F G R hF (strictOddW (strictOddPair 0 r) (strictOddPair 2 r))=0)
    (A : StrictFactorRing K) (hA : Irreducible A)
    (hAy : 0<strictFactorYDegree A)
    (hd : A∣strictOddW (strictOddPair 0 p) (strictOddPair 2 p)) :
    A∣strictOddW (strictOddPair 0 r) (strictOddPair 2 r) := by
  rw [strictOddW_eval] at hvp hvr
  -- cross product works with arbitrary W, not only a square
  have hx : strictOddPair 0 p*strictOddPair 2 r=strictOddPair 0 r*strictOddPair 2 p := by
    by_contra hn
    have hne : strictOddPair 0 p*strictOddPair 2 r-strictOddPair 0 r*strictOddPair 2 p≠0 := sub_ne_zero.mpr hn
    have hdeg : (strictOddPair 0 p*strictOddPair 2 r-strictOddPair 0 r*strictOddPair 2 p).natDegree≤2*q := by
      apply (natDegree_sub_le _ _).trans
      rw [max_le_iff]
      constructor <;> apply natDegree_mul_le.trans <;>
        have h1 := strictOddPair_degree (0:Fin 3) p <;>
        have h2 := strictOddPair_degree (2:Fin 3) p <;>
        have h3 := strictOddPair_degree (0:Fin 3) r <;>
        have h4 := strictOddPair_degree (2:Fin 3) r <;> omega
    apply hNo _ hne hdeg
    rw [eval₂_sub,eval₂_mul,eval₂_mul]
    linear_combination eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 r)*hvp-
      eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 p)*hvr
  have hb : strictOddPair 2 p≠0 := by
    intro hz
    rw [hz,eval₂_zero,mul_zero,add_zero] at hvp
    have ha : strictOddPair 0 p=0 := by
      by_contra hn
      exact hNo _ hn ((strictOddPair_degree _ _).trans (by omega)) hvp
    exact hp (by simp [strictOddW,ha,hz])
  have hprod := strictOddW_cross_mul _ _ _ _ hx
  have hdiv : A∣strictOddW (strictOddPair 0 r) (strictOddPair 2 r)*
        Bivariate.swap (C (strictOddPair 2 p)) := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left hd _
  rcases hA.prime.dvd_mul.mp hdiv with ha|ha
  · exact ha
  · exfalso
    have hbn : Bivariate.swap (C (strictOddPair 2 p))≠0 :=
      (map_ne_zero_iff _ Bivariate.swap.injective).mpr (C_ne_zero.mpr hb)
    obtain ⟨Q,hQ⟩ := ha
    have hQn : Q≠0 := by intro hz; exact hbn (by rw [hQ,hz,mul_zero])
    have hdeg : strictFactorYDegree (Bivariate.swap (C (strictOddPair 2 p)))≤0 := by
      rw [strictFactorYDegree_le_iff]
      intro s
      rw [natDegree_le_iff_coeff_eq_zero]
      intro v hv
      rw [strictFactorSwap_coeff,coeff_C]
      simp [show v≠0 by omega]
    rw [hQ,strictFactorYDegree_mul A Q hA.ne_zero hQn] at hdeg
    omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddNoProjection_scale
#print axioms Conjectures.Erdos.P931.strictOddNoProjection_twist
#print axioms Conjectures.Erdos.P931.strictOddFactor_positive
#print axioms Conjectures.Erdos.P931.strictOddW_common
