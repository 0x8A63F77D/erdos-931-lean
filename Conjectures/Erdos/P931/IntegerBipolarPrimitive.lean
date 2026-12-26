module
public import Conjectures.Erdos.P931.IntegerBipolarIdentity
public import Conjectures.Erdos.P931.StrictInteriorPrimitiveDegree

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

theorem integerHomogenized_aeval
    (P : ℂ[X]) (F : RatFunc ℂ) (m q : ℕ) (hP : P.natDegree≤q)
    (hFden : F.denom=X^m) :
    aeval F P*(RatFunc.X:RatFunc ℂ)^(m*q)=
      algebraMap ℂ[X] (RatFunc ℂ) (integerHomogenized P F.num m q) := by
  let U := algebraMap ℂ[X] (RatFunc ℂ) F.num
  let x : RatFunc ℂ := RatFunc.X
  have hx : x≠0 := by
    change algebraMap ℂ[X] (RatFunc ℂ) X≠0
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr X_ne_zero
  have hF : F=U/x^m := by
    rw [← RatFunc.num_div_denom F,hFden,map_pow,RatFunc.algebraMap_X]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  unfold integerHomogenized
  simp only [Algebra.smul_def,RatFunc.algebraMap_eq_C,map_sum,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change RatFunc.C (P.coeff i)*F^i*x^(m*q)=RatFunc.C (P.coeff i)*U^i*x^(m*(q-i))
  have hie : i≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : x^(m*q)=x^(m*i)*x^(m*(q-i)) := by
    rw [← pow_add,← Nat.mul_add,Nat.add_sub_cancel' hie]
  rw [hF,div_pow,← pow_mul,he]
  field_simp [pow_ne_zero _ hx]

theorem integerBipolar_actual_identity
    (F G : RatFunc ℂ) (P : ℂ[X]) (m d : ℕ)
    (hP : P.natDegree≤2*d) (hFden : F.denom=X^m) (hGden : G.denom=X^(m*d))
    (hN : integerHomogenized P F.num m (2*d)=G.num^2) :
    aeval F P=G^2 := by
  have h := integerHomogenized_aeval P F m (2*d) hP hFden
  rw [hN,map_pow,show m*(2*d)=m*d*2 by ring,pow_mul] at h
  let x : RatFunc ℂ := RatFunc.X
  have hx : x≠0 := by
    change algebraMap ℂ[X] (RatFunc ℂ) X≠0
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr X_ne_zero
  have hG : G=algebraMap ℂ[X] (RatFunc ℂ) G.num/x^(m*d) := by
    calc
      G = algebraMap ℂ[X] (RatFunc ℂ) G.num / algebraMap ℂ[X] (RatFunc ℂ) G.denom := (RatFunc.num_div_denom G).symm
      _ = _ := by rw [hGden,map_pow,RatFunc.algebraMap_X]
  rw [hG,div_pow]
  apply (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hx))).mpr
  exact h

/-- A genuine square relation and primitive generation force the
early rational map to have degree at most two. -/
theorem integerBipolar_primitive_degree
    (F G : RatFunc ℂ) (P : ℂ[X])
    (hF : ¬∃ c : ℂ,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin ℂ ({F,G}:Set (RatFunc ℂ))=⊤)
    (hrel : aeval F P=G^2) :
    max F.num.natDegree F.denom.natDegree≤2 := by
  let E := IntermediateField.adjoin ℂ ({F}:Set (RatFunc ℂ))
  let R : E[X] := X^2-C (strictEarlyCoeff F hF P)
  have hcoeff : R.coeff 2=1 := by simp [R]
  have hR : R≠0 := by
    intro hz
    rw [hz,coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hd : R.natDegree≤2 := by
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_X_pow,natDegree_C]; simp)
  have hz : aeval G R=0 := by
    simp only [R,map_sub,map_pow,aeval_X,aeval_C]
    change G^2-(strictEarlyCoeff F hF P : RatFunc ℂ)=0
    rw [strictEarlyCoeff_eval,hrel,sub_self]
  exact (strictPrimitive_degree_of_relation F G hgen R hR hz).trans hd

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerHomogenized_aeval
#print axioms Conjectures.Erdos.P931.integerBipolar_actual_identity
#print axioms Conjectures.Erdos.P931.integerBipolar_primitive_degree
