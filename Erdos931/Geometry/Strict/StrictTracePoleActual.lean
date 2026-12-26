module
public import Erdos931.Geometry.Strict.StrictTracePoleResultant

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K]

theorem strictTrace_padded_resultant_zero {A : Type*} [Field A]
    (P Q : A[X]) (x : A) (hP : P≠0) (m n : ℕ)
    (hm : P.natDegree≤m) (hn : Q.natDegree≤n)
    (hp : P.eval x=0) (hq : Q.eval x=0) : P.resultant Q m n=0 := by
  have hnc : ¬IsCoprime P Q := by
    rintro ⟨a,b,hab⟩
    have he := congrArg (eval x) hab
    simp [hp,hq] at he
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl hP,hnc⟩
  conv_lhs => rw [← Nat.add_sub_of_le hm,← Nat.add_sub_of_le hn]
  rw [resultant_add_left_deg _ _ _ _ _ le_rfl,resultant_add_right_deg _ _ _ _ _ le_rfl,hz,mul_zero,mul_zero]

theorem strictTracePoleRelation_vanish (F : RatFunc K) (hF : F≠0)
    (hdeg : F.denom.natDegree<F.num.natDegree) (U V : K[X]) (hV : V≠0) :
    strictBivEval F⁻¹ (algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) V)
      (strictTracePoleRelation F U V)=0 := by
  let u := algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) V
  let φ := strictBivEval F⁻¹ u
  let P := (strictTracePoleLeft F).map φ
  let Q := (strictTracePoleRight U V).map φ
  have he : φ.comp (C.comp C) = algebraMap K (RatFunc K) := by
    ext a
    simp [φ,strictBivEval]
  have hP : P=F.denom.map (algebraMap K (RatFunc K))-
      C F⁻¹*(F.num.map (algebraMap K (RatFunc K))) := by
    unfold P strictTracePoleLeft
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,Polynomial.map_map,he]
    simp [φ,strictBivEval]
  have hQ : Q=U.map (algebraMap K (RatFunc K))-C u*(V.map (algebraMap K (RatFunc K))) := by
    unfold Q strictTracePoleRight
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,Polynomial.map_map,he]
    simp [φ,strictBivEval]
  have hinj := (algebraMap K (RatFunc K)).injective
  have hPd : P.natDegree=F.num.natDegree := by
    rw [hP,natDegree_sub_eq_right_of_natDegree_lt]
    · rw [natDegree_C_mul (inv_ne_zero hF),natDegree_map_eq_of_injective hinj]
    · rw [natDegree_C_mul (inv_ne_zero hF),natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj]
      exact hdeg
  have hPn : P≠0 := by intro hz; rw [hz,natDegree_zero] at hPd; omega
  have hQd : Q.natDegree≤max U.natDegree V.natDegree := by
    rw [hQ]
    apply (natDegree_sub_le _ _).trans
    apply max_le_max natDegree_map_le
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact natDegree_map_le)
  have heval (p : K[X]) : (p.map (algebraMap K (RatFunc K))).eval RatFunc.X=algebraMap K[X] (RatFunc K) p := by
    rw [eval_map,← aeval_def,RatFunc.aeval_X_left_eq_algebraMap]
  have hPz : P.eval RatFunc.X=0 := by
    rw [hP,eval_sub,eval_mul,eval_C,heval,heval]
    have h := (div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr F.denom_ne_zero)).mp (RatFunc.num_div_denom F)
    rw [h,← mul_assoc,inv_mul_cancel₀ hF,one_mul,sub_self]
  have hQz : Q.eval RatFunc.X=0 := by
    rw [hQ,eval_sub,eval_mul,eval_C,heval,heval]
    dsimp [u]
    rw [div_mul_cancel₀ _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hV),sub_self]
  change φ ((strictTracePoleLeft F).resultant (strictTracePoleRight U V) F.num.natDegree
    (max U.natDegree V.natDegree))=0
  rw [← Polynomial.resultant_map_map]
  exact strictTrace_padded_resultant_zero P Q RatFunc.X hPn _ _ hPd.le hQd hPz hQz

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTrace_padded_resultant_zero
#print axioms Conjectures.Erdos.P931.strictTracePoleRelation_vanish
