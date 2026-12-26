module
public import Erdos931.Geometry.Strict.StrictEvenLinearCaps
public import Erdos931.Geometry.Late.StrictLateFourFactorDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

def strictRectRow (p : StrictShiftIndex n m→RatFunc K) : StrictFactorRing K :=
  ∑ i,monomial i.1.val (monomial i.2.val (p i))

theorem strictRectRow_coeff (p : StrictShiftIndex n m→RatFunc K) (i : StrictShiftIndex n m) :
    ((strictRectRow p).coeff i.1.val).coeff i.2.val=p i := by
  classical
  simp only [strictRectRow,finsetSum_coeff,coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    by_cases h1 : j.1.val=i.1.val
    · have h2 : j.2.val≠i.2.val := fun he=>hj (Prod.ext (Fin.ext h1) (Fin.ext he))
      rw [ite_eq_left h1,coeff_monomial_apply,ite_eq_right h2]
    · simp [h1]
  · simp

theorem strictRectRow_injective : Function.Injective (strictRectRow (K:=K) (n:=n) (m:=m)) := by
  intro p r h
  funext i
  rw [←strictRectRow_coeff p i,h,strictRectRow_coeff]

theorem strictRectRow_degree (p : StrictShiftIndex n m→RatFunc K) :
    (strictRectRow p).natDegree≤n ∧ strictFactorYDegree (strictRectRow p)≤m-1 := by
  constructor
  · unfold strictRectRow
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := i.1.isLt; omega)
  · rw [strictFactorYDegree_le_iff]
    intro s
    unfold strictRectRow
    rw [finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [coeff_monomial_apply]
    split_ifs
    · exact (natDegree_monomial_le _).trans (by have := i.2.isLt; omega)
    · simp

theorem strictRectRow_eval (F G R : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (p : StrictShiftIndex n m→RatFunc K) :
    strictFactorEval F G R hF (strictRectRow p)=
      ∑ i,strictFactorCoeffEval F hF (p i)*G^i.2.val*R^i.1.val := by
  unfold strictRectRow strictFactorEval
  change eval₂ (eval₂RingHom (strictFactorCoeffEval F hF) G) R _=_
  rw [eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_monomial]
  simp [eval₂_monomial]

def strictRectTwist (k : ℕ) (p : StrictShiftIndex n m→K[X]) : StrictShiftIndex n m→RatFunc K :=
  fun i=>algebraMap K[X] (RatFunc K) (p i*strictAPRootPoly k^i.1.val)

def strictRectTwistedRow (k : ℕ) (p : StrictShiftIndex n m→K[X]) : StrictFactorRing K :=
  strictRectRow (strictRectTwist k p)

theorem strictRectTwistedRow_nonzero (k : ℕ) (p : StrictShiftIndex n m→K[X]) (hp : p≠0) :
    strictRectTwistedRow k p≠0 := by
  intro h
  apply hp
  funext i
  have he := strictRectRow_coeff (strictRectTwist k p) i
  change ((strictRectTwistedRow k p).coeff i.1.val).coeff i.2.val=_ at he
  rw [h,coeff_zero,coeff_zero] at he
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp he.symm)).resolve_right
    (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)

theorem strictRectTwistedRow_degree (k : ℕ) (p : StrictShiftIndex n m→K[X]) :
    (strictRectTwistedRow k p).natDegree≤n ∧ strictFactorYDegree (strictRectTwistedRow k p)≤m-1 :=
  strictRectRow_degree _

variable [CharZero K] [DecidableEq K]

omit [CharZero K] [DecidableEq K] in
theorem strictRectRow_reflect (p : StrictShiftIndex n m→RatFunc K)
    (hodd : ∀ i,(i.1.val+i.2.val)%2≠0→p i=0) :
    strictFactorReflect (strictRectRow p)=strictRectRow p := by
  ext s v
  rw [strictFactorReflect_coeff]
  unfold strictRectRow
  rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_monomial_apply]
  by_cases hs : i.1.val=s
  · rw [ite_eq_left hs,coeff_monomial_apply]
    by_cases hv : i.2.val=v
    · rw [ite_eq_left hv,←hs,←hv,←pow_add]
      by_cases he : (i.1.val+i.2.val)%2=0
      · obtain ⟨r,hr⟩ := Nat.even_iff.mpr he
        rw [hr,pow_add,←mul_pow]
        simp
      · rw [hodd i he,mul_zero]
    · rw [ite_eq_right hv,mul_zero]
  · rw [ite_eq_right hs,coeff_zero,mul_zero]

omit [CharZero K] in
theorem strictEvenTwistedRow_reflect (k l M D j : ℕ)
    (p : strictEvenSpace (K:=K) k l M D j) :
    strictFactorReflect (strictRectTwistedRow k p.val)=strictRectTwistedRow k p.val := by
  apply strictRectRow_reflect
  intro i hi
  unfold strictRectTwist
  rw [strictEvenSpace_odd_zero k l M D j p i hi,zero_mul,map_zero]

variable [IsAlgClosed K]

theorem strictEvenTwistedRow_actual (k l j : ℕ) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (p : strictEvenSpace (K:=K) k l F.M G.M j) :
    strictFactorEval F.map G.map (strictTwistedActualRatio k l F.map G.map) hF
      (strictRectTwistedRow k p.val)=0 := by
  unfold strictRectTwistedRow
  rw [strictRectRow_eval]
  have h := strictEvenSpace_vanishes k l j F G hp he hinf hfin p
  rw [←strictRow_eval_actual,strictRow_eval] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  have he (t : K[X]) : strictFactorCoeffEval F.map hF (algebraMap K[X] (RatFunc K) t)=aeval F.map t :=
    strictEarlyCoeff_eval F.map hF t
  unfold strictRectTwist
  rw [he,map_mul,map_pow,strictTwistedActualRatio,div_pow]
  rw [aeval_def]
  field_simp [pow_ne_zero _ (strictRootEval_nonzero k F.map hF)]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRectRow_coeff
#print axioms Conjectures.Erdos.P931.strictRectRow_injective
#print axioms Conjectures.Erdos.P931.strictRectTwistedRow_degree
#print axioms Conjectures.Erdos.P931.strictRectTwistedRow_nonzero
#print axioms Conjectures.Erdos.P931.strictEvenTwistedRow_reflect
#print axioms Conjectures.Erdos.P931.strictEvenTwistedRow_actual
