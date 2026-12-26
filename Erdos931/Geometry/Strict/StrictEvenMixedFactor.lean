module
public import Erdos931.Geometry.Strict.StrictEvenLogProjection
public import Erdos931.Geometry.Late.StrictLateFourMixedFactor

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem strictEven_no_pureT (i : Fin 2) (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q)
    (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 6*(strictEvenLogLength i-3)<F.M) (A : StrictFactorRing K) (hA : A≠0)
    (hdeg : A.natDegree≤3) (hz : strictFactorEval F.map G.map
      (strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) hF A=0) :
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
  have hzR : aeval (G.map^(strictEvenLogExponent 0)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) R=0 := by
    change eval₂ (algebraMap (IntermediateField.adjoin K {F.map}) (RatFunc K)) (1*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) R=0
    rw [one_mul,show R=P.map e.toRingHom from rfl,eval₂_map]
    rw [← he] at hz
    change eval₂ (Polynomial.eval₂RingHom (strictFactorCoeffEval F.map hF) G.map) _ (P.map C)=0 at hz
    rw [eval₂_map] at hz
    have hh : (eval₂RingHom (strictFactorCoeffEval F.map hF) G.map).comp C=
      strictFactorCoeffEval F.map hF := by ext a; simp
    rwa [hh] at hz
  have h := strictEvenLog_absolute_degree i 0 k F G hF hG hFd hGd hmode hgen R hRn hzR
  have hRd : R.natDegree=P.natDegree := natDegree_map_eq_of_injective (f:=e.toRingHom) e.injective P
  rw [hRd,hPd] at h
  fin_cases i <;> norm_num [strictEvenLogLength,strictEvenLogOrder] at hM h <;> omega


theorem strictEven_no_bidegree11 (i : Fin 2) (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 6*(strictEvenLogLength i-3)<F.M) (A : StrictFactorRing K) (hA : Irreducible A)
    (hvan : strictFactorEval F.map G.map (strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) hF A=0)
    (hY : strictFactorYDegree (strictReflectedFactor A)=1)
    (hT : (strictReflectedFactor A).natDegree=1)
    (_hpos : 0<A.natDegree) : False := by
  classical
  have ha : Associated (strictFactorReflect A) A := by
    by_contra hn
    have he : strictReflectedFactor A=A*strictFactorReflect A := by unfold strictReflectedFactor; rw [ite_eq_right hn]
    rw [he,natDegree_mul hA.ne_zero (strictFactorReflect_irreducible hA).ne_zero,
      strictFactorReflect_outer_degree] at hT
    omega
  have he : strictReflectedFactor A=A := by unfold strictReflectedFactor; rw [ite_eq_left ha]
  rw [he] at hY hT
  obtain ⟨ε,hε,hpar⟩ := strictReflectedFactor_parity A hA.ne_zero
  rw [he] at hpar
  let a := (A.coeff 0).coeff 0
  let b := (A.coeff 0).coeff 1
  let c := (A.coeff 1).coeff 0
  let d := (A.coeff 1).coeff 1
  have hy := (strictFactorYDegree_le_iff A 1).mp hY.le
  have hform : A=C (C d*X+C c)*X+C (C b*X+C a) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hT.le,eq_X_add_C_of_natDegree_le_one (hy 1),
      eq_X_add_C_of_natDegree_le_one (hy 0)]
  have hcoef (s v : ℕ) : (-1:RatFunc K)^s*(-1:RatFunc K)^v*(A.coeff s).coeff v=
      ε*(A.coeff s).coeff v := by
    have h := congrArg (fun B : StrictFactorRing K=>(B.coeff s).coeff v) hpar
    rw [strictFactorReflect_coeff,coeff_C_mul,coeff_C_mul] at h
    exact h
  let E := IntermediateField.adjoin K {F.map}
  let φ := strictFactorCoeffEval F.map hF
  let T := strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map
  have ht : T≠0 := by
    unfold T
    rw [strictTwistedActualRatio_eq k (strictEvenLogLength i) F.map G.map hF hG]
    exact div_ne_zero (strictRationalDerivative_nonzero G.map hG)
      (mul_ne_zero (strictRootEval_nonzero (strictEvenLogLength i) G.map hG) (strictRationalDerivative_nonzero F.map hF))
  have hg : G.map≠0 := fun h=>hG ⟨0,by simp [h]⟩
  have heval : (φ d*G.map+φ c)*T+(φ b*G.map+φ a)=0 := by
    rw [hform] at hvan
    simpa [strictFactorEval,φ,T] using hvan
  have hφ (z : RatFunc K) : φ z∈E := strictFactorCoeffEval_mem F.map hF z
  have hφn (z : RatFunc K) (hz : z≠0) : φ z≠0 :=
    (map_ne_zero_iff _ (strictFactorCoeffEval_injective F.map hF)).mpr hz
  rcases hε with hε|hε
  · have hb0 : b=0 := by
      have hh := hcoef 0 1
      rw [hε] at hh
      change (-1:RatFunc K)^0*(-1)^1*b=1*b at hh
      norm_num at hh
      linear_combination -hh/2
    have hc0 : c=0 := by
      have hh := hcoef 1 0
      rw [hε] at hh
      change (-1:RatFunc K)^1*(-1)^0*c=1*c at hh
      norm_num at hh
      linear_combination -hh/2
    rw [hb0,hc0,map_zero,zero_mul,zero_add,add_zero] at heval
    have hd0 : d≠0 := by
      intro h
      simp only [h,hb0,hc0,C_0,zero_mul,zero_add,add_zero] at hform
      rw [hform,natDegree_C] at hT
      omega
    have hm : G.map*T= -φ a/φ d := by
      apply (eq_div_iff (hφn d hd0)).mpr
      linear_combination heval
    have hh : G.map^(strictEvenLogExponent 1)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map∈E := by
      rw [show strictEvenLogExponent 1=1 from rfl,zpow_one]
      change G.map*T∈E
      rw [hm]
      exact E.div_mem (E.neg_mem (hφ a)) (hφ d)
    have hh' := strictEvenLog_field_degree i 1 k F G hF hG hFd hGd hmode hgen hh
    fin_cases i <;> norm_num [strictEvenLogLength,strictEvenLogOrder] at hM hh' <;> omega
  · have ha0 : a=0 := by
      have hh := hcoef 0 0
      rw [hε] at hh
      change (-1:RatFunc K)^0*(-1)^0*a=(-1)*a at hh
      norm_num at hh
      linear_combination hh/2
    have hd0 : d=0 := by
      have hh := hcoef 1 1
      rw [hε] at hh
      change (-1:RatFunc K)^1*(-1)^1*d=(-1)*d at hh
      norm_num at hh
      linear_combination hh/2
    rw [ha0,hd0,map_zero,zero_mul,zero_add,add_zero] at heval
    have hc0 : c≠0 := by
      intro hz
      simp only [hz,ha0,hd0,C_0,zero_mul,zero_add,add_zero] at hform
      rw [hform,natDegree_C] at hT
      omega
    have hm : G.map⁻¹*T= -φ b/φ c := by
      apply (eq_div_iff (hφn c hc0)).mpr
      apply (mul_left_cancel₀ hg)
      field_simp [hg]
      linear_combination heval
    have hh : G.map^(strictEvenLogExponent 2)*strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map∈E := by
      rw [show strictEvenLogExponent 2= -1 from rfl,zpow_neg_one]
      change G.map⁻¹*T∈E
      rw [hm]
      exact E.div_mem (E.neg_mem (hφ b)) (hφ c)
    have hh' := strictEvenLog_field_degree i 2 k F G hF hG hFd hGd hmode hgen hh
    fin_cases i <;> norm_num [strictEvenLogLength,strictEvenLogOrder] at hM hh' <;> omega

/-- The reflected factor required in the final rank contradiction is
genuinely mixed, and cannot have bidegree (1,1). -/
theorem strictEven_reflected_mixed (i : Fin 2) (k : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 6*(strictEvenLogLength i-3)<F.M) (A : StrictFactorRing K) (hA : Irreducible A)
    (hdeg : A.natDegree≤3) (hpos : 0<A.natDegree)
    (hvan : strictFactorEval F.map G.map (strictTwistedActualRatio k (strictEvenLogLength i) F.map G.map) hF A=0) :
    1≤strictFactorYDegree (strictReflectedFactor A) ∧ 1≤(strictReflectedFactor A).natDegree ∧
      (strictFactorYDegree (strictReflectedFactor A)≠1 ∨ (strictReflectedFactor A).natDegree≠1) := by
  have hy := strictEven_no_pureT i k F G hF hG hFd hGd hmode hgen hM A hA.ne_zero hdeg hvan
  have h₁ : 1≤strictFactorYDegree (strictReflectedFactor A) := by
    unfold strictReflectedFactor
    split
    · omega
    · rw [strictFactorYDegree_mul _ _ hA.ne_zero (strictFactorReflect_irreducible hA).ne_zero]
      omega
  have h₂ : 1≤(strictReflectedFactor A).natDegree := by
    unfold strictReflectedFactor
    split
    · omega
    · rw [natDegree_mul hA.ne_zero (strictFactorReflect_irreducible hA).ne_zero]
      omega
  refine ⟨h₁,h₂,?_⟩
  by_contra! hh
  exact strictEven_no_bidegree11 i k F G hF hG hFd hGd hmode hgen hM A hA hvan hh.1 hh.2 hpos

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEven_no_pureT
#print axioms Conjectures.Erdos.P931.strictEven_no_bidegree11
#print axioms Conjectures.Erdos.P931.strictEven_reflected_mixed
