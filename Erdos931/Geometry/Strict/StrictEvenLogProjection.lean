module
public import Erdos931.Geometry.Strict.StrictEvenLogProducts

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def strictEvenLogOrder (i : Fin 2) (j : Fin 3) : ℕ :=
  ![strictEvenLogLength i-1,strictEvenLogLength i-2,strictEvenLogLength i] j

omit [CharZero K] [IsAlgClosed K] in
theorem strictEvenLog_order_params (i : Fin 2) (j : Fin 3) :
    0<strictEvenLogOrder i j ∧
    (strictEvenLogOrder i j:ℤ)+1=(strictEvenLogLength i:ℤ)-strictEvenLogExponent j ∧
    strictEvenLogOrder i j≤strictEvenLogLength i := by
  fin_cases i <;> fin_cases j <;> decide

omit [IsAlgClosed K] in
theorem strictEvenLog_order (i : Fin 2) (j : Fin 3) :
    ¬(X:K[X])^(strictEvenLogOrder i j+1)∣
      strictReverseLogPolynomial (strictEvenLogPos (K:=K) i j)-
        strictReverseLogPolynomial (strictEvenLogNeg i j) := by
  have hs := strictEvenLog_order_params i j
  exact strictLocalLog_order_AP _ _ (strictEvenLog_length i j) _ _ _ hs.1 hs.2.1
    _ (strictEvenLog_scale_nonzero i j) (strictEvenLogSum_identity i j)

omit [IsAlgClosed K] in
theorem strictEvenLog_derivative (δ : Derivation K (RatFunc K) (RatFunc K))
    (i : Fin 2) (j : Fin 3) (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    δ (strictLogValue g (strictEvenLogPos i j)/strictLogValue g (strictEvenLogNeg i j))=
      (strictLogValue g (strictEvenLogPos i j)/strictLogValue g (strictEvenLogNeg i j))*
        (algebraMap K (RatFunc K) (strictEvenLogScale i j)*g^(strictEvenLogExponent j)/
          aeval g (strictAPRootPoly (K:=K) (strictEvenLogLength i)))*δ g := by
  rw [←strictEvenLogSum_identity i j g hg,δ.leibniz_div,strictLogValue_derivative δ g hg,strictLogValue_derivative δ g hg]
  simp only [smul_eq_mul]
  field_simp [strictLogValue_ne_zero g hg (strictEvenLogNeg i j)]

variable [DecidableEq K]

theorem strictEvenLog_absolute_degree (i : Fin 2) (j : Fin 3) (k : ℕ)
    (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (P : (IntermediateField.adjoin K {F.map})[X]) (hP : P≠0)
    (hz : aeval (G.map^(strictEvenLogExponent j)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) P=0) :
    F.M≤P.natDegree*strictEvenLogOrder i j := by
  let h := G.map^(strictEvenLogExponent j)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map
  have hd := strictEvenLog_derivative (strictDerivationBy F.map) i j G.map hG
  apply strictLocalLog_absolute_degree F G hF hG hFd hGd hmode hgen h
    (strictEvenLogScale i j) (strictEvenLogPos i j) (strictEvenLogNeg i j)
    (strictEvenLog_length i j) _ _ (strictEvenLog_order i j) P hP hz
  rw [hd]
  unfold h
  rw [strictTwistedActualRatio_eq k (strictEvenLogLength i) F.map G.map hF hG]
  change _*_ *((rationalDerivative F.map)⁻¹*rationalDerivative G.map)=_
  ring

theorem strictEvenLog_field_degree (i : Fin 2) (j : Fin 3) (k : ℕ)
    (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hh : G.map^(strictEvenLogExponent j)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map∈
      IntermediateField.adjoin K {F.map}) :
    F.M≤strictEvenLogOrder i j := by
  let a : IntermediateField.adjoin K {F.map} := ⟨_,hh⟩
  have h := strictEvenLog_absolute_degree i j k F G hF hG hFd hGd hmode hgen
    (X-C a) (X_sub_C_ne_zero _) (by simp [a])
  rw [natDegree_X_sub_C,one_mul] at h
  exact h

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenLog_order
#print axioms Conjectures.Erdos.P931.strictEvenLog_absolute_degree
#print axioms Conjectures.Erdos.P931.strictEvenLog_field_degree
