module
public import Erdos931.Geometry.Strict.StrictOddLogProducts
public import Erdos931.Geometry.Strict.StrictLocalLogProjection
public import Erdos931.Geometry.Strict.StrictOddLinearFactor

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem strictOddLog_absolute_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0→G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (j : Fin 3)
    (ho : ¬(X:K[X])^strictOddLogLength j∣
      strictReverseLogPolynomial (strictOddLogPos j)-strictReverseLogPolynomial (strictOddLogNeg j))
    (P : (IntermediateField.adjoin K {F.map})[X]) (hP : P≠0)
    (hz : aeval (strictTwistedActualRatio k (strictOddLogLength j) F.map G.map) P=0) :
    F.M≤P.natDegree*(strictOddLogLength j-1) := by
  let h := strictTwistedActualRatio k (strictOddLogLength j) F.map G.map
  have hd := strictOddLog_derivative (strictDerivationBy F.map) j G.map hG
  have hdx : strictDerivationBy F.map (strictLogValue G.map (strictOddLogPos j)/strictLogValue G.map (strictOddLogNeg j))=
      (algebraMap K (RatFunc K) (strictOddLogScale j)*h)*
      (strictLogValue G.map (strictOddLogPos j)/strictLogValue G.map (strictOddLogNeg j)) := by
    rw [hd]
    unfold h
    rw [strictTwistedActualRatio_eq k (strictOddLogLength j) F.map G.map hF hG]
    change _*_ *((rationalDerivative F.map)⁻¹*rationalDerivative G.map)=_
    ring
  have hn : strictOddLogLength j-1+1=strictOddLogLength j := by
    fin_cases j <;> decide
  exact strictLocalLog_absolute_degree F G hF hG hFd hGd hmode hgen h
    (strictOddLogScale j) (strictOddLogPos j) (strictOddLogNeg j)
    (strictOddLog_length j) hdx (strictOddLogLength j-1) (by rw [hn]; exact ho) P hP hz

/-- No low Y-free relation, once the disk-bound degree is larger than
the exact multiplicative trace projection cap. The statement is for
the original R as consumed by the rank filtration. -/
theorem strictOddLog_noProjection (k q : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0→G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (j : Fin 3) (hM : 2*q*(strictOddLogLength j-1)<F.M)
    (ho : ¬(X:K[X])^strictOddLogLength j∣
      strictReverseLogPolynomial (strictOddLogPos j)-strictReverseLogPolynomial (strictOddLogNeg j)) :
    strictOddNoProjection q F.map (strictAPRationalRatio k (strictOddLogLength j) F.map G.map) hF := by
  let T := strictTwistedActualRatio k (strictOddLogLength j) F.map G.map
  have hNoT : strictOddNoProjection q F.map T hF := by
    intro P hP hd hv
    let φ := (RatFunc.algEquivOfTranscendental F.map (RatFunc.transcendental_of_ne_C F.map hF)).toRingHom
    let Q := P.map φ
    have hQ : Q≠0 := (Polynomial.map_ne_zero_iff (RatFunc.algEquivOfTranscendental F.map
      (RatFunc.transcendental_of_ne_C F.map hF)).injective).mpr hP
    have hQd : Q.natDegree≤2*q := natDegree_map_le.trans hd
    have hz : aeval T Q=0 := by
      unfold Q
      rw [aeval_def,eval₂_map]
      exact hv
    have hb := strictOddLog_absolute_degree k F G hF hG hFd hGd hmode hgen j ho Q hQ hz
    have hm := Nat.mul_le_mul_right (strictOddLogLength j-1) hQd
    omega
  let c := algebraMap K[X] (RatFunc K) ((strictAPRootPoly k : K[X]))
  have hc : c≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (strictAPRootPoly_monic k).ne_zero
  have he : strictFactorCoeffEval F.map hF c=aeval F.map (strictAPRootPoly k) := strictEarlyCoeff_eval F.map hF _
  have ht : strictFactorCoeffEval F.map hF c*T = strictAPRationalRatio k (strictOddLogLength j) F.map G.map := by
    rw [he]
    unfold T strictTwistedActualRatio
    rw [mul_comm,div_mul_cancel₀ _ (strictRootEval_nonzero k F.map hF)]
  have hNo := strictOddNoProjection_scale q F.map T hF c hc hNoT
  rwa [ht] at hNo

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddLog_absolute_degree
#print axioms Conjectures.Erdos.P931.strictOddLog_noProjection
