module
public import Conjectures.Erdos.P931.StrictLateFourLogDerivative

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

def strictLogPolynomial (s : List K) : K[X] := (s.map fun a=>X-C a).prod

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem strictLogPolynomial_monic_degree (s : List K) :
    (strictLogPolynomial s).Monic ∧ (strictLogPolynomial s).natDegree=s.length := by
  induction s with
  | nil => simp [strictLogPolynomial]
  | cons a s ih =>
    change ((X-C a)*strictLogPolynomial s).Monic ∧ ((X-C a)*strictLogPolynomial s).natDegree=s.length+1
    refine ⟨(monic_X_sub_C a).mul ih.1,?_⟩
    rw [natDegree_mul (X_sub_C_ne_zero a) ih.1.ne_zero,natDegree_X_sub_C,ih.2,add_comm]

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem strictLogPolynomial_aeval (g : RatFunc K) (s : List K) :
    aeval g (strictLogPolynomial s)=strictLogValue g s := by
  induction s with
  | nil => simp [strictLogPolynomial,strictLogValue]
  | cons a s ih =>
    change aeval g ((X-C a)*strictLogPolynomial s)=(g-algebraMap K (RatFunc K) a)*strictLogValue g s
    rw [map_mul,map_sub,aeval_X,aeval_C,ih]

omit [DecidableEq K] [IsAlgClosed K] in
theorem strictLateFourLog_poly_eval3 (j : Fin 3) :
    (strictLogPolynomial (strictLateFourLogPos (K:=K) j)).eval 3=0 ∧
      (strictLogPolynomial (strictLateFourLogNeg (K:=K) j)).eval 3≠0 := by
  fin_cases j <;> norm_num [strictLogPolynomial,strictLateFourLogPos,strictLateFourLogNeg,
    List.map_replicate,List.prod_replicate,List.map_append,List.prod_append,eval_mul,eval_pow]

/-- The actual primitive map degree over K(F,h) is bounded by the full
rational degree of the explicit logarithm argument for j=0,1,-1. -/
theorem strictLateFourLog_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q)
    (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (j : Fin 3) :
    let h := strictLateFourLogWeight j G.map*strictTwistedActualRatio k 4 F.map G.map
    let E := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
    Module.finrank E (RatFunc K)≤(strictLateFourLogPos (K:=K) j).length := by
  let h := strictLateFourLogWeight j G.map*strictTwistedActualRatio k 4 F.map G.map
  let E := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  let U := strictTraceProduct G.map (strictLateFourLogPos j)
  let V := strictTraceProduct G.map (strictLateFourLogNeg j)
  let x := strictLogValue G.map (strictLateFourLogPos j)/strictLogValue G.map (strictLateFourLogNeg j)
  let δ := strictDerivationBy F.map
  let a : E := ⟨algebraMap K (RatFunc K) (strictLateFourLogScale j)*h,
    E.mul_mem (E.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ (by simp))⟩
  have hd := strictLateFourLog_derivative δ j G.map hG
  have hdx : δ x=(a:RatFunc K)*x := by
    change δ x=(algebraMap K (RatFunc K) (strictLateFourLogScale j)*h)*x
    rw [show δ x=_ from hd]
    unfold h
    rw [strictTwistedActualRatio_eq k 4 F.map G.map hF hG]
    change _*_ *((rationalDerivative F.map)⁻¹*rationalDerivative G.map)=_
    dsimp [x]
    ring
  have hlen := strictLateFourLog_length (K:=K) j
  obtain ⟨hu,hul⟩ := strictTraceProduct_degree G.map G.degree_lt (strictLateFourLogPos j)
  obtain ⟨hv,hvl⟩ := strictTraceProduct_degree G.map G.degree_lt (strictLateFourLogNeg j)
  rw [← hlen] at hv hvl
  have hGn : G.map.num≠0 := by intro hz; have hh := G.degree_lt; rw [hz,natDegree_zero] at hh; omega
  have hV : V≠0 := by
    intro hz
    change V.leadingCoeff=_ at hvl
    rw [hz,leadingCoeff_zero] at hvl
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hGn) hvl.symm
  have hval (hq : F.Q≠0) : U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0 := by
    have hgq := hmode hq
    have hd0 : G.map.denom.coeff 0=0 := by rw [hGd,coeff_X_pow]; simp [Ne.symm hgq]
    have hn0 : G.map.num.coeff 0≠0 := by
      apply LowerEndpoint.ratFunc_num_constant_ne_zero G.map _ (by exact Nat.pos_of_ne_zero hgq)
      intro z hz
      rw [hGd,roots_X_pow] at hz
      exact (by simpa using hz : G.Q≠0 ∧ z=0).2
    dsimp [U,V]
    rw [strictTraceProduct_coeff_zero _ hd0,strictTraceProduct_coeff_zero _ hd0,hlen]
    exact ⟨rfl,pow_ne_zero _ hn0⟩
  have hratio := strictLateFourLog_product_ratio j G.map
  change algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V=x at hratio
  have hxE : x∈E := by
    rw [← hratio]
    apply strictTracePole_descent F.map hF F.degree_lt U V F.Q _ hFd F.degree_lt.le hu hv
      (hul.trans hvl.symm) hV hval E (IntermediateField.subset_adjoin _ _ (by simp)) δ
      (strictDerivationBy_adjoin_pair_closed F.map h hF) _ a
    · rwa [hratio]
    · intro y hy
      change (rationalDerivative F.map)⁻¹*rationalDerivative y=0 at hy
      have hz := (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (strictRationalDerivative_nonzero F.map hF))
      obtain ⟨c,hc⟩ := strictRationalDerivation_constants y hz
      rw [hc]
      exact E.algebraMap_mem _
  let u : E := ⟨x,hxE⟩
  let A := strictLogPolynomial (strictLateFourLogPos (K:=K) j)
  let B := strictLogPolynomial (strictLateFourLogNeg (K:=K) j)
  let P := A.map (algebraMap K E)-C u*B.map (algebraMap K E)
  have hx0 : x≠0 := div_ne_zero (strictLogValue_ne_zero G.map hG _) (strictLogValue_ne_zero G.map hG _)
  have hP : P≠0 := by
    intro hz
    have he := congrArg (eval (algebraMap K E 3)) hz
    dsimp [P] at he
    rw [eval_sub,eval_mul,eval_C,eval_map_apply,eval_map_apply,eval_zero] at he
    obtain ⟨hA,hB⟩ := strictLateFourLog_poly_eval3 (K:=K) j
    change A.eval 3=0 at hA
    change B.eval 3≠0 at hB
    rw [hA,map_zero,zero_sub,neg_eq_zero] at he
    exact hx0 (congrArg Subtype.val ((mul_eq_zero.mp he).resolve_right ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hB)))
  have hzP : aeval G.map P=0 := by
    dsimp [P]
    rw [map_sub,map_mul,aeval_C]
    simp only [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq]
    rw [← aeval_def,← aeval_def,strictLogPolynomial_aeval,strictLogPolynomial_aeval]
    change strictLogValue G.map (strictLateFourLogPos j)-x*strictLogValue G.map (strictLateFourLogNeg j)=0
    dsimp [x]
    rw [div_mul_cancel₀ _ (strictLogValue_ne_zero G.map hG _),sub_self]
  have hPdeg : P.natDegree≤(strictLateFourLogPos (K:=K) j).length := by
    dsimp [P]
    apply (natDegree_sub_le _ _).trans
    rw [max_le_iff]
    constructor
    · exact natDegree_map_le.trans (strictLogPolynomial_monic_degree _).2.le
    · apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add,hlen]
      exact natDegree_map_le.trans (strictLogPolynomial_monic_degree _).2.le
  have htop : IntermediateField.adjoin E {G.map}=⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K:=K),IntermediateField.restrictScalars_adjoin_eq_sup]
    have hFmem : F.map∈E := IntermediateField.subset_adjoin _ _ (by simp)
    have hgmem : G.map∈IntermediateField.adjoin K {G.map} := IntermediateField.subset_adjoin _ _ (by simp)
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    simp only [Set.pair_subset_iff]
    exact ⟨(le_sup_left : E≤E⊔IntermediateField.adjoin K {G.map}) hFmem,(le_sup_right : IntermediateField.adjoin K {G.map}≤E⊔IntermediateField.adjoin K {G.map}) hgmem⟩
  have hi : IsIntegral E G.map := (show IsAlgebraic E G.map from ⟨P,hP,hzP⟩).isIntegral
  have hf := IntermediateField.adjoin.finrank hi
  rw [htop,IntermediateField.finrank_top'] at hf
  change Module.finrank E (RatFunc K)≤_
  rw [hf]
  exact (natDegree_le_of_dvd (minpoly.dvd E G.map hzP) hP).trans hPdeg

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLogPolynomial_monic_degree
#print axioms Conjectures.Erdos.P931.strictLogPolynomial_aeval
#print axioms Conjectures.Erdos.P931.strictLateFourLog_poly_eval3
#print axioms Conjectures.Erdos.P931.strictLateFourLog_degree
