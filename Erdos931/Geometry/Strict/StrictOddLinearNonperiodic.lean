module
public import Erdos931.Geometry.Strict.StrictOddLinearTwisted

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Substitution of actual G² for symbolic W retains T degree;
therefore the existing primitive differential-field obstruction
also forbids periodic W-linear factors. -/
theorem strictOddActualFactor_nonperiodic (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : StrictFactorRing K) (hP : P≠0)
    (hz : strictFactorEval F (G^2) (strictTwistedActualRatio k l F G) hF P=0)
    (hdeg : P.natDegree<max G.num.natDegree G.denom.natDegree)
    (h : K) (hh : h≠0) : ¬Associated (strictFactorShift h P) P := by
  intro ha
  obtain ⟨a,han,Q,hQn,hQd,hQ⟩ := strictPeriodicFactor_constant h hh P hP ha
  have he := congrArg (strictFactorEval F (G^2) (strictTwistedActualRatio k l F G) hF) hQ
  rw [hz,map_mul,strictFactorEval_const] at he
  have hn : strictFactorCoeffEval F hF a≠0 :=
    (map_ne_zero_iff _ (strictFactorCoeffEval_injective F hF)).mpr han
  have hvan : strictFactorEval F (G^2) (strictTwistedActualRatio k l F G) hF
      (strictFactorConstEmbed Q)=0 := (mul_eq_zero.mp he.symm).resolve_left hn
  rw [strictFactorEval_constEmbed] at hvan
  let σ : K[X]→+*K[X] := compRingHom (X^2)
  have hσ : Function.Injective σ := by
    intro p r hpr
    apply sub_eq_zero.mp
    have hx : σ (p-r)=0 := by rw [map_sub,hpr,sub_self]
    change (p-r).comp (X^2)=0 at hx
    rcases comp_eq_zero_iff.mp hx with hzero|hzero
    · exact hzero
    · have hd := congrArg Polynomial.natDegree hzero.2
      rw [natDegree_X_pow,natDegree_C] at hd
      omega
  let Q' := Q.map σ
  have hQ'n : Q'≠0 := (Polynomial.map_ne_zero_iff hσ).mpr hQn
  have hQ'd : Q'.natDegree=P.natDegree := (natDegree_map_eq_of_injective hσ _).trans hQd
  have hQ'v : strictBivEval G (strictTwistedActualRatio k l F G) Q'=0 := by
    unfold strictBivEval Q'
    change eval₂ (aeval G).toRingHom (strictTwistedActualRatio k l F G) (Q.map σ)=0
    rw [eval₂_map]
    have hσe : (aeval G).toRingHom.comp σ=(aeval (G^2)).toRingHom := by
      apply RingHom.ext
      intro p
      change aeval G (p.comp (X^2))=aeval (G^2) p
      rw [aeval_def,eval₂_comp,eval₂_pow,eval₂_X,← aeval_def]
    rw [hσe]
    exact hvan
  have hd := strictTwistedActualRatio_relation_degree k l F G hF hG hgen Q' hQ'n hQ'v
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddActualFactor_nonperiodic
