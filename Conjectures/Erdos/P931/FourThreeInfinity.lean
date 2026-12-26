module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Polynomial Exclusive
variable {K : Type*} [Field K]

def invParam : LS K := HahnSeries.single (-1) 1
def atInfPoly : K[X] →ₐ[K] LS K := aeval invParam

theorem atInfMono (v : K) (k : ℕ) :
    atInfPoly (C v * X^k) = HahnSeries.single (-(k:ℤ)) v := by
  rw [atInfPoly,map_mul,map_pow,aeval_X,aeval_C,LaurentSeries.algebraMap_apply]
  change HahnSeries.single (0:ℤ) v * (HahnSeries.single (-1:ℤ) (1:K))^k = _
  rw [HahnSeries.single_pow,HahnSeries.single_mul_single]
  simp

theorem atInfLead (p : K[X]) :
    jetOrder (-(p.natDegree:ℤ)) (atInfPoly p) ∧
    (atInfPoly p).coeff (-(p.natDegree:ℤ)) = p.leadingCoeff := by
  have e : atInfPoly p =
      (∑ i ∈ Finset.range p.natDegree, (HahnSeries.single (-(i:ℤ)) (p.coeff i) : LS K)) +
        HahnSeries.single (-(p.natDegree:ℤ)) p.leadingCoeff := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow,map_sum,Finset.sum_range_succ]
    simp only [atInfMono,leadingCoeff]
  rw [e]
  have q := sumOrder (n := -(p.natDegree:ℤ)+1) (Finset.range p.natDegree)
    (fun i => (HahnSeries.single (-(i:ℤ)) (p.coeff i) : LS K)) (by
      intro i hi j hj
      have h := Finset.mem_range.mp hi
      simp [show j ≠ -(i:ℤ) by omega])
  constructor
  · apply add (lower q (by omega))
    intro j hj
    simp [ne_of_lt hj]
  rw [HahnSeries.coeff_add,q _ (by omega)]
  simp

theorem atInfInjective : Function.Injective (atInfPoly (K := K)) := by
  intro p q he
  by_contra hn
  have t := (atInfLead (p-q)).2
  rw [map_sub,he,sub_self,HahnSeries.coeff_zero] at t
  exact (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)) t.symm

def atInf : RatFunc K →ₐ[K] LS K :=
  RatFunc.liftAlgHom atInfPoly
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ atInfInjective)

theorem atInfApply (f : RatFunc K) :
    atInf f = atInfPoly f.num / atInfPoly f.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact RatFunc.liftAlgHom_apply_div _ _ _ _

theorem infinityLead (f : RatFunc K) (hf : f ≠ 0) :
    jetOrder (infinityOrder f) (atInf f) ∧ (atInf f).coeff (infinityOrder f) ≠ 0 := by
  have a := atInfLead f.num
  have b := atInfLead f.denom
  have x := a.2.trans_ne (leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hf))
  have y := b.2.trans_ne (leadingCoeff_ne_zero.mpr f.denom_ne_zero)
  have t := coeff_div_at_bound a.1 b.1 x y
  rw [atInfApply,show infinityOrder f = -(f.num.natDegree:ℤ) - -(f.denom.natDegree:ℤ) by
    unfold infinityOrder RatFunc.intDegree; omega]
  exact ⟨t.1,t.2.trans_ne (div_ne_zero x y)⟩

local notation "D" => LaurentSeries.derivative K
def jac : LS K := D invParam

theorem jacLead : jetOrder (-2) (jac (K := K)) ∧ (jac (K := K)).coeff (-2) ≠ 0 := by
  constructor
  · intro j hj
    rw [jac,coeff_derivative_laurent]
    simp [invParam,show j+1 ≠ -1 by omega]
  rw [jac,coeff_derivative_laurent]
  norm_num [invParam]

theorem chainPoly (p : K[X]) :
    D (atInfPoly p) = jac * atInfPoly (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [derivative_C,map_zero,mul_zero,atInfPoly,aeval_C,LaurentSeries.algebraMap_apply]
    change D (seriesConstant a) = 0
    ext j
    rw [coeff_derivative_laurent,HahnSeries.coeff_zero]
    by_cases e : j+1 = 0
    · simp [e]
    simp [seriesConstant,e]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_mul,
      laurent_derivative_mul,ih,map_add,map_mul atInfPoly (derivative _) X]
    have e : D (atInfPoly (X : K[X])) = jac := by rw [atInfPoly,aeval_X]; rfl
    rw [e]
    ring

theorem chainRat (f : RatFunc K) :
    D (atInf f) = jac * atInf (rationalDerivative f) := by
  have hq : atInfPoly f.denom ≠ 0 := fun h => f.denom_ne_zero
    (atInfInjective (h.trans (map_zero _).symm))
  have e (p q : K[X]) :
      atInf (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
        atInfPoly p / atInfPoly q := RatFunc.liftAlgHom_apply_div _ _ _ _
  rw [atInfApply,laurent_derivative_div _ _ hq,chainPoly,chainPoly,
    rationalDerivative,e,wronskian,map_sub,map_mul,map_mul,map_pow]
  ring

#print axioms chainRat
#print axioms jacLead
#print axioms atInfLead
#print axioms infinityLead
end Conjectures.Erdos.P931.FourThree
