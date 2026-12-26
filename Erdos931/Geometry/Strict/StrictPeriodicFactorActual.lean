module
public import Erdos931.Geometry.Strict.StrictPeriodicFactor

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Faithful evaluation of the coefficient field K(X) at a nonconstant
early map F. No denominators are evaluated at a scalar point. -/
def strictFactorCoeffEval (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) :
    RatFunc K→+*RatFunc K :=
  (algebraMap (IntermediateField.adjoin K {F}) (RatFunc K)).comp
    (RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF)).toRingHom

theorem strictFactorCoeffEval_injective (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) :
    Function.Injective (strictFactorCoeffEval F hF) :=
  (algebraMap (IntermediateField.adjoin K {F}) (RatFunc K)).injective.comp
    (RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF)).injective

theorem strictFactorCoeffEval_constant (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) (c : K) :
    strictFactorCoeffEval F hF (algebraMap K (RatFunc K) c)=algebraMap K (RatFunc K) c := by
  unfold strictFactorCoeffEval
  rw [RingHom.comp_apply]
  change (algebraMap (IntermediateField.adjoin K {F}) (RatFunc K))
    ((RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF))
      (algebraMap K (RatFunc K) c))=_
  rw [AlgEquiv.commutes,← IsScalarTower.algebraMap_apply]

def strictFactorEval (F G T : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c) :
    (RatFunc K)[X][X]→+*RatFunc K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (strictFactorCoeffEval F hF) G) T

theorem strictFactorEval_const (F G T : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (a : RatFunc K) : strictFactorEval F G T hF (C (C a))=strictFactorCoeffEval F hF a := by
  unfold strictFactorEval
  simp

theorem strictFactorEval_constEmbed (F G T : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (P : K[X][X]) :
    strictFactorEval F G T hF (strictFactorConstEmbed P)=strictBivEval G T P := by
  unfold strictFactorEval strictFactorConstEmbed strictBivEval
  change eval₂ (Polynomial.eval₂RingHom (strictFactorCoeffEval F hF) G) T
    (P.map (Polynomial.mapRingHom (algebraMap K (RatFunc K))))=
      eval₂ (aeval G).toRingHom T P
  rw [eval₂_map]
  have he : (Polynomial.eval₂RingHom (strictFactorCoeffEval F hF) G).comp
      (Polynomial.mapRingHom (algebraMap K (RatFunc K)))=(aeval G).toRingHom := by
    apply RingHom.ext
    intro p
    change eval₂ (strictFactorCoeffEval F hF) G (p.map (algebraMap K (RatFunc K)))=aeval G p
    rw [eval₂_map,aeval_def]
    have hcomp : (strictFactorCoeffEval F hF).comp (algebraMap K (RatFunc K))=
      algebraMap K (RatFunc K) := RingHom.ext (strictFactorCoeffEval_constant F hF)
    rw [hcomp]
  rw [he]

variable [CharZero K] [DecidableEq K]

/-- Actual periodic-factor contradiction: every nonzero factor of
T-degree below deg G which vanishes at (F,G,T₀) is not associated
to any nonzero translate. The proof permits arbitrary X-degrees. -/
theorem strictActualFactor_nonperiodic (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : (RatFunc K)[X][X]) (hP : P≠0)
    (hz : strictFactorEval F G (strictTwistedActualRatio k l F G) hF P=0)
    (hdeg : P.natDegree<max G.num.natDegree G.denom.natDegree)
    (h : K) (hh : h≠0) : ¬Associated (strictFactorShift h P) P := by
  intro ha
  obtain ⟨a,han,Q,hQn,hQd,hQ⟩ := strictPeriodicFactor_constant h hh P hP ha
  have he := congrArg (strictFactorEval F G (strictTwistedActualRatio k l F G) hF) hQ
  rw [hz,map_mul,strictFactorEval_const] at he
  have hn : strictFactorCoeffEval F hF a≠0 :=
    (map_ne_zero_iff _ (strictFactorCoeffEval_injective F hF)).mpr han
  have hvan : strictFactorEval F G (strictTwistedActualRatio k l F G) hF
      (strictFactorConstEmbed Q)=0 := (mul_eq_zero.mp he.symm).resolve_left hn
  rw [strictFactorEval_constEmbed] at hvan
  have hd := strictTwistedActualRatio_relation_degree k l F G hF hG hgen Q hQn hvan
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorCoeffEval_injective
#print axioms Conjectures.Erdos.P931.strictFactorCoeffEval_constant
#print axioms Conjectures.Erdos.P931.strictFactorEval_const
#print axioms Conjectures.Erdos.P931.strictFactorEval_constEmbed
#print axioms Conjectures.Erdos.P931.strictActualFactor_nonperiodic
