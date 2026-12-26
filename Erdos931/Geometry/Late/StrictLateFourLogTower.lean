module
public import Erdos931.Geometry.Late.StrictLateFourLogDegree
public import Erdos931.Geometry.Strict.StrictReflectedFactorParity

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- A degree-q relation for the actual weighted twisted ratio gives an
absolute degree bound q times the degree of its logarithm argument. -/
theorem strictLateFourLog_absolute_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q)
    (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (j : Fin 3) (P : (IntermediateField.adjoin K {F.map})[X]) (hP : P≠0)
    (hz : aeval (strictLateFourLogWeight j G.map*strictTwistedActualRatio k 4 F.map G.map) P=0) :
    F.M≤P.natDegree*(strictLateFourLogPos (K:=K) j).length := by
  let h := strictLateFourLogWeight j G.map*strictTwistedActualRatio k 4 F.map G.map
  let E := IntermediateField.adjoin K {F.map}
  let V := IntermediateField.adjoin E {h}
  let W := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  have hVW : V.restrictScalars K=W := by
    unfold V W E
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,← IntermediateField.adjoin_union]
    simp only [Set.singleton_union,Set.pair_comm]
  have hdim := strictLateFourLog_degree k F G hF hG hFd hGd hmode hgen j
  change Module.finrank W (RatFunc K)≤_ at hdim
  rw [← hVW] at hdim
  have hi : IsIntegral E h := (show IsAlgebraic E h from ⟨P,hP,hz⟩).isIntegral
  have hf : Module.finrank E V≤P.natDegree := by
    rw [IntermediateField.adjoin.finrank hi]
    exact natDegree_le_of_dvd (minpoly.dvd E h hz) hP
  have ht := Module.finrank_mul_finrank E V (RatFunc K)
  rw [RatFunc.finrank_eq_max_natDegree] at ht
  change _=max F.M F.Q at ht
  rw [max_eq_left (show F.Q≤F.M from F.degree_lt.le)] at ht
  rw [← ht]
  exact Nat.mul_le_mul hf hdim

/-- Special case where the weighted twisted ratio lies in K(F). -/
theorem strictLateFourLog_field_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q)
    (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (j : Fin 3)
    (hh : strictLateFourLogWeight j G.map*strictTwistedActualRatio k 4 F.map G.map∈
      IntermediateField.adjoin K {F.map}) : F.M≤18 := by
  let a : IntermediateField.adjoin K {F.map} := ⟨_,hh⟩
  have h := strictLateFourLog_absolute_degree k F G hF hG hFd hGd hmode hgen j
    (X-C a) (X_sub_C_ne_zero _) (by simp [a])
  rw [natDegree_X_sub_C,one_mul] at h
  exact h.trans (strictLateFourLog_length_bound j)

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
/-- The coefficient evaluator takes values in the actual early field. -/
theorem strictFactorCoeffEval_mem (F : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (a : RatFunc K) : strictFactorCoeffEval F hF a∈IntermediateField.adjoin K {F} :=
  (RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF) a).property

/-- Exclude an actual pure-T factor of degree at most six. -/
theorem strictLateFour_no_pureT (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q)
    (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 36<F.M) (A : StrictFactorRing K) (hA : A≠0)
    (hdeg : A.natDegree≤6) (hz : strictFactorEval F.map G.map
      (strictTwistedActualRatio k 4 F.map G.map) hF A=0) :
    0<strictFactorYDegree A := by
  by_contra! hn
  let P := A.map (evalRingHom (0:RatFunc K))
  have he : P.map C=A := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro s
    rw [coeff_map,coeff_map]
    change C ((A.coeff s).eval 0)=_
    rw [← coeff_zero_eq_eval_zero]
    exact (eq_C_of_natDegree_le_zero ((strictFactorYDegree_le_iff A 0).mp hn s)).symm
  have hP : P≠0 := by intro h; exact hA (by rw [← he,h,Polynomial.map_zero])
  have hPd : P.natDegree=A.natDegree := by rw [← he,natDegree_map_eq_of_injective C_injective]
  let e := RatFunc.algEquivOfTranscendental F.map (RatFunc.transcendental_of_ne_C F.map hF)
  let R := P.map e.toRingHom
  have hRn : R≠0 := (Polynomial.map_ne_zero_iff e.injective).mpr hP
  have hzR : aeval (strictLateFourLogWeight 0 G.map*strictTwistedActualRatio k 4 F.map G.map) R=0 := by
    change eval₂ (algebraMap (IntermediateField.adjoin K {F.map}) (RatFunc K)) (1*strictTwistedActualRatio k 4 F.map G.map) R=0
    rw [one_mul,show R=P.map e.toRingHom from rfl,eval₂_map]
    rw [← he] at hz
    change eval₂ (Polynomial.eval₂RingHom (strictFactorCoeffEval F.map hF) G.map) _ (P.map C)=0 at hz
    rw [eval₂_map] at hz
    have hh : (eval₂RingHom (strictFactorCoeffEval F.map hF) G.map).comp C=
      strictFactorCoeffEval F.map hF := by ext a; simp
    rwa [hh] at hz
  have h := strictLateFourLog_absolute_degree k F G hF hG hFd hGd hmode hgen 0 R hRn hzR
  have hRd : R.natDegree=P.natDegree := natDegree_map_eq_of_injective (f:=e.toRingHom) e.injective P
  rw [hRd,hPd,show (strictLateFourLogPos (K:=K) 0).length=4 from rfl] at h
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourLog_absolute_degree
#print axioms Conjectures.Erdos.P931.strictLateFourLog_field_degree
#print axioms Conjectures.Erdos.P931.strictFactorCoeffEval_mem
#print axioms Conjectures.Erdos.P931.strictLateFour_no_pureT
