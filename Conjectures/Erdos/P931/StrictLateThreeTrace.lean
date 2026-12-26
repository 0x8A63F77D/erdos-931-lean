module
public import Conjectures.Erdos.P931.StrictLateFourLogTower

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

omit [DecidableEq K] [IsAlgClosed K] in
/-- The late-three centered labels are -2,0,2. Their logarithm
argument is the rational function (G^2-4)/G^2 of degree two. -/
theorem strictLateThree_RootPoly :
    (strictAPRootPoly 3 : K[X])=X*(X^2-C 4) := by
  simp [strictAPRootPoly,Finset.prod_range_succ,strictAPLabel,C_ofNat]
  ring

theorem strictLateThreeTrace_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤) :
    Module.finrank (IntermediateField.adjoin K ({F.map,strictTwistedActualRatio k 3 F.map G.map}:Set (RatFunc K))) (RatFunc K)≤2 := by
  let h := strictTwistedActualRatio k 3 F.map G.map
  let E := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  let x := (G.map^2-4)/G.map^2
  let U : K[X] := G.map.num^2-C 4*G.map.denom^2
  let V : K[X] := G.map.num^2
  let δ := strictDerivationBy F.map
  let a : E := ⟨8*h,E.mul_mem (by norm_num) (IntermediateField.subset_adjoin _ _ (by simp))⟩
  have hg : G.map≠0 := fun h=>hG ⟨0,by simp [h]⟩
  have hgL := strictRootEval_nonzero 3 G.map hG
  rw [strictLateThree_RootPoly, map_mul,map_sub,map_pow,aeval_X,aeval_C,map_ofNat] at hgL
  have hG4 : G.map^2-4≠0 := (mul_ne_zero_iff.mp hgL).2
  have hdx : δ x=(a:RatFunc K)*x := by
    change δ ((G.map^2-4)/G.map^2)=8*h*((G.map^2-4)/G.map^2)
    have hδ4 : δ (4:RatFunc K)=0 := δ.map_natCast 4
    rw [δ.leibniz_div,map_sub,hδ4,sub_zero,δ.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    unfold h
    rw [strictTwistedActualRatio_eq k 3 F.map G.map hF hG,strictLateThree_RootPoly,map_mul,map_sub,map_pow,aeval_X,aeval_C,map_ofNat]
    rw [show δ G.map=(rationalDerivative F.map)⁻¹*rationalDerivative G.map from rfl]
    field_simp [hg,hG4,strictRationalDerivative_nonzero F.map hF]
    ring
  have hGn : G.map.num≠0 := RatFunc.num_ne_zero hg
  have hv : V.natDegree=2*G.M := by simp [V,natDegree_pow,InfinityPoleMap.M]
  have hl : (C (4:K)*G.map.denom^2).natDegree<V.natDegree := by
    rw [natDegree_C_mul (by norm_num : (4:K)≠0),natDegree_pow,hv]
    have h := G.degree_lt
    change G.Q<G.M at h
    change 2*G.Q<2*G.M
    omega
  have hu : U.natDegree=V.natDegree := natDegree_sub_eq_left_of_natDegree_lt hl
  have hlead : U.leadingCoeff=V.leadingCoeff := by
    rw [leadingCoeff,hu]
    change (V-C 4*G.map.denom^2).coeff V.natDegree=V.leadingCoeff
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hl,sub_zero,coeff_natDegree]
  have hratio : algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V=x := by
    unfold U V x
    rw [map_sub,map_mul,map_pow,map_pow,RatFunc.algebraMap_C,show RatFunc.C (4:K)=(4:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 4]
    have h := (div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr G.map.denom_ne_zero)).mp (RatFunc.num_div_denom G.map)
    rw [h]
    field_simp [hg, (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr G.map.denom_ne_zero]
  have hval (hq : F.Q≠0) : U.coeff 0=V.coeff 0 ∧ V.coeff 0≠0 := by
    have hgq := hmode hq
    have hd0 : G.map.denom.coeff 0=0 := by rw [hGd,coeff_X_pow]; simp [Ne.symm hgq]
    have hn0 : G.map.num.coeff 0≠0 := by
      apply LowerEndpoint.ratFunc_num_constant_ne_zero G.map _ (by exact Nat.pos_of_ne_zero hgq)
      intro z hz
      rw [hGd,roots_X_pow] at hz
      exact (by simpa using hz : G.Q≠0 ∧ z=0).2
    change (V-C 4*G.map.denom^2).coeff 0=V.coeff 0 ∧ V.coeff 0≠0
    rw [coeff_sub,coeff_C_mul,pow_two,mul_coeff_zero,hd0,zero_mul,mul_zero,sub_zero]
    exact ⟨rfl,by dsimp [V]; rw [pow_two,mul_coeff_zero]; exact mul_ne_zero hn0 hn0⟩
  have hxE : x∈E := by
    rw [← hratio]
    apply strictTracePole_descent F.map hF F.degree_lt U V F.Q _ hFd F.degree_lt.le (hu.trans hv) hv hlead
      (pow_ne_zero _ hGn) hval E (IntermediateField.subset_adjoin _ _ (by simp)) δ
      (strictDerivationBy_adjoin_pair_closed F.map h hF) _ a
    · rwa [hratio]
    · intro y hy
      change (rationalDerivative F.map)⁻¹*rationalDerivative y=0 at hy
      have hz := (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (strictRationalDerivative_nonzero F.map hF))
      obtain ⟨c,hc⟩ := strictRationalDerivation_constants y hz
      rw [hc]
      exact E.algebraMap_mem _
  have hEq : 4/(1-x)=G.map^2 := by
    dsimp [x]
    field_simp [hg]
    ring
  have hGsq : G.map^2∈E := by
    rw [← hEq]
    exact E.div_mem (by norm_num) (E.sub_mem E.one_mem hxE)
  let P : E[X] := X^2-C ⟨G.map^2,hGsq⟩
  have hPmonic : P.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have hPdeg : P.natDegree=2 := natDegree_X_pow_sub_C _
  have hPz : aeval G.map P=0 := by simp [P]
  have htop : IntermediateField.adjoin E {G.map}=⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K:=K),IntermediateField.restrictScalars_adjoin_eq_sup]
    have hf : F.map∈E := IntermediateField.subset_adjoin _ _ (by simp)
    have hg' : G.map∈IntermediateField.adjoin K {G.map} := IntermediateField.subset_adjoin _ _ (by simp)
    apply top_unique
    rw [← hgen]
    exact IntermediateField.adjoin_le_iff.mpr (by simp only [Set.pair_subset_iff]; exact
      ⟨(le_sup_left : E≤E⊔IntermediateField.adjoin K {G.map}) hf,(le_sup_right : IntermediateField.adjoin K {G.map}≤E⊔IntermediateField.adjoin K {G.map}) hg'⟩)
  have hi : IsIntegral E G.map := (show IsAlgebraic E G.map from ⟨P,hPmonic.ne_zero,hPz⟩).isIntegral
  have hf := IntermediateField.adjoin.finrank hi
  rw [htop,IntermediateField.finrank_top'] at hf
  change Module.finrank E (RatFunc K)≤2
  rw [hf,← hPdeg]
  exact natDegree_le_of_dvd (minpoly.dvd E G.map hPz) hPmonic.ne_zero

theorem strictLateThree_absolute_degree (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (P : (IntermediateField.adjoin K {F.map})[X]) (hP : P≠0)
    (hz : aeval (strictTwistedActualRatio k 3 F.map G.map) P=0) :
    F.M≤2*P.natDegree := by
  let h := strictTwistedActualRatio k 3 F.map G.map
  let E := IntermediateField.adjoin K {F.map}
  let V := IntermediateField.adjoin E {h}
  let W := IntermediateField.adjoin K ({F.map,h}:Set (RatFunc K))
  have hVW : V.restrictScalars K=W := by
    unfold V W E
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,← IntermediateField.adjoin_union]
    simp only [Set.singleton_union,Set.pair_comm]
  have hdim := strictLateThreeTrace_degree k F G hF hG hFd hGd hmode hgen
  change Module.finrank W (RatFunc K)≤2 at hdim
  rw [← hVW] at hdim
  have hi : IsIntegral E h := (show IsAlgebraic E h from ⟨P,hP,hz⟩).isIntegral
  have hf : Module.finrank E V≤P.natDegree := by
    rw [IntermediateField.adjoin.finrank hi]
    exact natDegree_le_of_dvd (minpoly.dvd E h hz) hP
  have ht := Module.finrank_mul_finrank E V (RatFunc K)
  rw [RatFunc.finrank_eq_max_natDegree] at ht
  change _=max F.M F.Q at ht
  rw [max_eq_left (show F.Q≤F.M from F.degree_lt.le)] at ht
  rw [← ht,mul_comm 2]
  exact Nat.mul_le_mul hf hdim

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateThree_RootPoly
#print axioms Conjectures.Erdos.P931.strictLateThreeTrace_degree
#print axioms Conjectures.Erdos.P931.strictLateThree_absolute_degree
