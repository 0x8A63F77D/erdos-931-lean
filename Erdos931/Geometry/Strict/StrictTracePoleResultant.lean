module
public import Erdos931.Geometry.Strict.StrictTraceSpecialization

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Only the first M Sylvester columns can have Z-degree one. -/
theorem strictTrace_resultant_degree_leftConst (P Q : K[X][X][X]) (m n : ℕ)
    (hp : ∀ i,(P.coeff i).natDegree≤0)
    (hq : ∀ i,(Q.coeff i).natDegree≤1) :
    (P.resultant Q m n).natDegree≤m := by
  classical
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin m,((P.sylvester Q m n) (σ (i.castAdd n)) (i.castAdd n)).natDegree)≤m := by
    calc
      _≤ ∑ _i : Fin m,1 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
        split_ifs
        · exact hq _
        · simp
      _=_ := by simp
  have h2 : (∑ i : Fin n,((P.sylvester Q m n) (σ (i.natAdd m)) (i.natAdd m)).natDegree)≤0 := by
    calc
      _≤∑ _i : Fin n,0 := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
        split_ifs
        · exact hp _
        · simp
      _=_ := by simp
  omega

def strictTracePoleLeft (F : RatFunc K) : K[X][X][X] :=
  (F.denom.map (C.comp C))-C (C X)*(F.num.map (C.comp C))

def strictTracePoleRight (U V : K[X]) : K[X][X][X] :=
  U.map (C.comp C)-C X*(V.map (C.comp C))

def strictTracePoleRelation (F : RatFunc K) (U V : K[X]) : K[X][X] :=
  (strictTracePoleLeft F).resultant (strictTracePoleRight U V) F.num.natDegree
    (max U.natDegree V.natDegree)

theorem strictTracePoleRelation_degree (F : RatFunc K) (U V : K[X]) :
    (strictTracePoleRelation F U V).natDegree≤F.num.natDegree := by
  unfold strictTracePoleRelation
  apply strictTrace_resultant_degree_leftConst
  · intro i
    simp only [strictTracePoleLeft,coeff_sub,coeff_C_mul,coeff_map,RingHom.comp_apply,← C_mul,← map_sub,natDegree_C]
    exact le_rfl
  · intro i
    simp only [strictTracePoleRight,coeff_sub,coeff_C_mul,coeff_map,RingHom.comp_apply]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C,max_le_iff]
    exact ⟨by omega,natDegree_mul_le.trans (by simp)⟩

/-- At W=0 the actual denominator t^Q retains exactly Q finite roots.
Padding the resultant to degree M records the missing infinite roots. -/
theorem strictTracePoleRelation_special (F : RatFunc K) (U V : K[X])
    (M Q n : ℕ) (hm : F.num.natDegree=M) (hQ : F.denom=(X:K[X])^Q)
    (hqm : Q≤M) (hU : U.natDegree=n) (hV : V.natDegree=n)
    (hlead : U.leadingCoeff=V.leadingCoeff) (hV0 : V≠0)
    (hval : Q≠0 → U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0) :
    ∃ c : K,c≠0 ∧ (strictTracePoleRelation F U V).map (evalRingHom 0)=C c*(X-C 1)^M := by
  let ψ := Polynomial.mapRingHom (evalRingHom (0:K))
  let R : K[X][X] := U.map C-C X*(V.map C)
  have hL : (strictTracePoleLeft F).map ψ=(X:K[X][X])^Q := by
    rw [strictTracePoleLeft,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,Polynomial.map_map]
    have he : ψ.comp (C.comp C) = (C : K→+*K[X]) := by ext a; simp [ψ]
    rw [he]
    simp [ψ,hQ]
  have hR : (strictTracePoleRight U V).map ψ=R := by
    rw [strictTracePoleRight,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,Polynomial.map_map]
    have he : ψ.comp (C.comp C) = (C : K→+*K[X]) := by ext a; simp [ψ]
    rw [he]
    simp [ψ,R]
  have hRn : R.natDegree≤n := by
    unfold R
    apply (natDegree_sub_le _ _).trans
    rw [max_le_iff]
    refine ⟨natDegree_map_le.trans hU.le, natDegree_mul_le.trans ?_⟩
    rw [natDegree_C,zero_add]
    exact natDegree_map_le.trans hV.le
  have hleadR : R.coeff n=C V.leadingCoeff*(1-X) := by
    simp only [R,coeff_sub,coeff_map,coeff_C_mul,← hU,coeff_natDegree]
    rw [hU,← hV,coeff_natDegree,hlead]
    ring
  have hzeroR (hq : Q≠0) : R.coeff 0=C (V.coeff 0)*(1-X) := by
    simp [R,(hval hq).1]
    ring
  have he : (strictTracePoleRelation F U V).map (evalRingHom 0)=
      ((X:K[X][X])^Q).resultant R M n := by
    unfold strictTracePoleRelation
    change ψ ((strictTracePoleLeft F).resultant (strictTracePoleRight U V) F.num.natDegree (max U.natDegree V.natDegree))=_
    rw [← Polynomial.resultant_map_map,hm,hU,hV,max_self,hL,hR]
  have hpad : ((X:K[X][X])^Q).resultant R M n =
      (-1)^(n*(M-Q))*R.coeff n^(M-Q)*R.coeff 0^Q := by
    conv_lhs => rw [← Nat.add_sub_of_le hqm]
    rw [Polynomial.resultant_add_left_deg _ _ _ _ _ (by simp),Polynomial.resultant_X_pow_left _ _ _ hRn]
  rw [he,hpad,hleadR]
  have hneg : (1-X:K[X])=C (-1)*(X-C 1) := by simp
  by_cases hq : Q=0
  · subst Q
    simp only [Nat.sub_zero,pow_zero,mul_one]
    refine ⟨(-1:K)^(n*M)*V.leadingCoeff^M*(-1)^M,?_,?_⟩
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hV0))) (pow_ne_zero _ (by norm_num))
    rw [hneg]
    simp only [mul_pow,← C_pow]
    have hsign : (-1:K[X])=C (-1) := by simp
    rw [hsign,← C_pow]
    simp only [C_mul]
    ring
  · rw [hzeroR hq,hneg]
    refine ⟨(-1:K)^(n*(M-Q))*V.leadingCoeff^(M-Q)*(V.coeff 0)^Q*(-1)^M,?_,?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hV0))) (pow_ne_zero _ (hval hq).2)) (pow_ne_zero _ (by norm_num))
    simp only [mul_pow,← C_pow]
    have hsign : (-1:K[X])=C (-1) := by simp
    rw [hsign,← C_pow]
    have hpow : (X-C (1:K))^M=(X-C (1:K))^(M-Q)*(X-C (1:K))^Q := by rw [← pow_add,Nat.sub_add_cancel hqm]
    have hsignpow : (-1:K)^M=(-1:K)^(M-Q)*(-1:K)^Q := by rw [← pow_add,Nat.sub_add_cancel hqm]
    rw [hpow,hsignpow]
    simp only [C_mul]
    ring

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTrace_resultant_degree_leftConst
#print axioms Conjectures.Erdos.P931.strictTracePoleRelation_degree
#print axioms Conjectures.Erdos.P931.strictTracePoleRelation_special
