module
public import Erdos931.Geometry.Strict.StrictDifferentialAlgebraic

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- T₀ is the genuine twisted ratio R/H(F), in the exact variables
used in late-four nonperiodicity. -/
def strictTwistedActualRatio (k l : ℕ) (F G : RatFunc K) : RatFunc K :=
  strictAPRationalRatio k l F G / aeval F (strictAPRootPoly (K:=K) k)

omit [CharZero K] [DecidableEq K] in
theorem strictRootEval_nonzero (k : ℕ) (F : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) : aeval F (strictAPRootPoly (K:=K) k)≠0 :=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp
    (RatFunc.transcendental_of_ne_C F hF))).mpr (strictAPRootPoly_monic (K:=K) k).ne_zero

theorem strictMarkedLogForm_eq_aeval (k : ℕ) (F : RatFunc K) :
    markedLogForm (strictAPLabels (K:=K) k) F=rationalDerivative F/aeval F (strictAPRootPoly (K:=K) k) := by
  rw [markedLogForm,strictAPRootPoly_eq_prod,map_prod]
  simp

theorem strictTwistedActualRatio_eq (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c) :
    strictTwistedActualRatio k l F G=rationalDerivative G/
      (aeval G (strictAPRootPoly (K:=K) l)*rationalDerivative F) := by
  unfold strictTwistedActualRatio strictAPRationalRatio
  rw [strictMarkedLogForm_eq_aeval,strictMarkedLogForm_eq_aeval]
  field_simp [strictRootEval_nonzero k F hF,strictRootEval_nonzero l G hG,
    strictRationalDerivative_nonzero F hF]

theorem strictTwistedActualRatio_derivative (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c) :
    strictDerivationBy G F=(aeval G (strictAPRootPoly (K:=K) l)*strictTwistedActualRatio k l F G)⁻¹ := by
  rw [strictTwistedActualRatio_eq k l F G hF hG]
  change (rationalDerivative G)⁻¹*rationalDerivative F=_
  field_simp [strictRootEval_nonzero l G hG,strictRationalDerivative_nonzero F hF,
    strictRationalDerivative_nonzero G hG]

/-- If F,G generate K(t), then G and the actual twisted ratio T₀ also
generate K(t). This is the differential-field step in the paper's
proof of late-four nonperiodicity. -/
theorem strictTwistedActualRatio_primitive (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤) :
    IntermediateField.adjoin K ({G,strictTwistedActualRatio k l F G}:Set (RatFunc K))=⊤ := by
  apply strictDerivationBy_primitive_field F G _ hG hgen
  rw [strictTwistedActualRatio_derivative k l F G hF hG]
  let V := IntermediateField.adjoin K ({G,strictTwistedActualRatio k l F G}:Set (RatFunc K))
  have hGm : G∈V := IntermediateField.subset_adjoin _ _ (by simp)
  have hTm : strictTwistedActualRatio k l F G∈V := IntermediateField.subset_adjoin _ _ (by simp)
  have hL : aeval G (strictAPRootPoly (K:=K) l)∈V := by
    generalize strictAPRootPoly (K:=K) l=P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact V.add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact V.mul_mem (V.algebraMap_mem a) (pow_mem hGm n)
  exact V.inv_mem (V.mul_mem hL hTm)

/-- Any genuine nonzero constant-coefficient relation C₀(G,T₀)=0
forces the late map degree to be at most the T-degree of C₀. This
is valid without any X-degree cap on the original kernel row. -/
theorem strictTwistedActualRatio_relation_degree (k l : ℕ) (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : ¬∃ c : K,G=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : K[X][X]) (hP : P≠0)
    (hz : strictBivEval G (strictTwistedActualRatio k l F G) P=0) :
    max G.num.natDegree G.denom.natDegree≤P.natDegree :=
  strictPrimitive_degree_of_bivEval G _ hG (strictTwistedActualRatio_primitive k l F G hF hG hgen) P hP hz

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRootEval_nonzero
#print axioms Conjectures.Erdos.P931.strictMarkedLogForm_eq_aeval
#print axioms Conjectures.Erdos.P931.strictTwistedActualRatio_eq
#print axioms Conjectures.Erdos.P931.strictTwistedActualRatio_derivative
#print axioms Conjectures.Erdos.P931.strictTwistedActualRatio_primitive
#print axioms Conjectures.Erdos.P931.strictTwistedActualRatio_relation_degree
