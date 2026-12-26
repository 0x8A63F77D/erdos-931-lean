module
public import Erdos931.Geometry.Strict.StrictReflectedFactorProduct
public import Erdos931.Geometry.Late.StrictLateFourActualFactor

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Degree in the inner variable Y (as opposed to outer T). -/
def strictFactorYDegree (P : StrictFactorRing K) : ℕ := (Bivariate.swap P).natDegree

theorem strictFactorSwap_coeff (P : StrictFactorRing K) (s v : ℕ) :
    ((Bivariate.swap P).coeff s).coeff v=(P.coeff v).coeff s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial_apply]
      by_cases hs : s=m <;> by_cases hv : v=n <;> simp [hs,hv,eq_comm]

theorem strictFactorYDegree_le_iff (P : StrictFactorRing K) (d : ℕ) :
    strictFactorYDegree P≤d ↔ ∀ s,(P.coeff s).natDegree≤d := by
  unfold strictFactorYDegree
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h s v hv
    have hh := congrArg (fun p : (RatFunc K)[X]=>p.coeff s) (h v hv)
    simpa only [strictFactorSwap_coeff,coeff_zero] using hh
  · intro h v hv
    ext s
    rw [strictFactorSwap_coeff,coeff_zero]
    exact h s v hv

theorem strictFactorYDegree_mul (P Q : StrictFactorRing K) (hp : P≠0) (hq : Q≠0) :
    strictFactorYDegree (P*Q)=strictFactorYDegree P+strictFactorYDegree Q := by
  unfold strictFactorYDegree
  rw [map_mul,natDegree_mul
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hq)]

theorem strictFactorShift_swap (h : K) (P : StrictFactorRing K) :
    Bivariate.swap (strictFactorShift h P)=strictFactorShift h (Bivariate.swap P) := by
  ext s v
  rw [strictFactorSwap_coeff,strictFactorShift_coeff,strictFactorShift_coeff,strictFactorSwap_coeff]

theorem strictFactorShift_TDegree (h : K) (P : StrictFactorRing K) :
    (strictFactorShift h P).natDegree=P.natDegree := by
  unfold strictFactorShift
  exact natDegree_map_eq_of_injective (f:=Polynomial.mapRingHom (strictRatShift h).toRingHom)
    (Polynomial.map_injective _ (strictRatShiftEquiv h).injective) P

theorem strictFactorShift_YDegree (h : K) (P : StrictFactorRing K) :
    strictFactorYDegree (strictFactorShift h P)=strictFactorYDegree P := by
  unfold strictFactorYDegree
  rw [strictFactorShift_swap,strictFactorShift_TDegree]

/-- The actual twisted fourteen-monomial row is reflection-fixed. -/
theorem strictLateFourTwistedFactorRow_reflect (k : ℕ) (p : Fin 14→K[X]) :
    strictFactorReflect (strictLateFourTwistedFactorRow k p)=strictLateFourTwistedFactorRow k p := by
  ext s v
  rw [strictFactorReflect_coeff]
  unfold strictLateFourTwistedFactorRow strictLateFourRow
  rw [finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_monomial_apply]
  by_cases hs : strictLateFourS i=s
  · rw [ite_eq_left hs,coeff_monomial_apply]
    by_cases hv : strictLateFourV i=v
    · rw [ite_eq_left hv,←hs,←hv]
      have he : (-1:RatFunc K)^strictLateFourS i*(-1:RatFunc K)^strictLateFourV i=1 := by
        fin_cases i <;> norm_num [strictLateFourS,strictLateFourV]
      rw [he,one_mul]
    · rw [ite_eq_right hv,mul_zero]
  · rw [ite_eq_right hs,coeff_zero,mul_zero]

theorem strictLateFourTwistedFactorRow_bidegree (k : ℕ) (p : Fin 14→K[X]) :
    strictFactorYDegree (strictLateFourTwistedFactorRow k p)≤3 ∧
      (strictLateFourTwistedFactorRow k p).natDegree≤6 := by
  rw [strictFactorYDegree_le_iff]
  have h := strictLateFourRow_degree (fun i=>algebraMap K[X] (RatFunc K)
    (p i*strictAPRootPoly k^strictLateFourS i))
  exact ⟨h.2,h.1⟩

/-- Exact bidegree bound from a finite product of distinct shifted
factors dividing a genuine nonzero row. -/
theorem strictFactorShift_product_degree (C P : StrictFactorRing K)
    (hc : C≠0) (hp : P≠0) (S : Finset K)
    (hd : (∏ h∈S,strictFactorShift h C)∣P) :
    S.card*strictFactorYDegree C≤strictFactorYDegree P ∧
      S.card*C.natDegree≤P.natDegree := by
  classical
  have hn (h : K) : strictFactorShift h C≠0 := by
    rw [← strictFactorShiftEquiv_apply]
    exact (map_ne_zero_iff _ (strictFactorShiftEquiv h).injective).mpr hc
  have hprod : (∏ h∈S,strictFactorShift h C)≠0 :=
    Finset.prod_ne_zero_iff.mpr fun h _=>hn h
  have hy : strictFactorYDegree (∏ h∈S,strictFactorShift h C)=S.card*strictFactorYDegree C := by
    unfold strictFactorYDegree
    rw [map_prod,natDegree_prod _ _ (fun i _=>
      (map_ne_zero_iff _ Bivariate.swap.injective).mpr (hn i))]
    change (∑ h∈S,strictFactorYDegree (strictFactorShift h C))=S.card*strictFactorYDegree C
    simp_rw [strictFactorShift_YDegree]
    simp
  have ht : (∏ h∈S,strictFactorShift h C).natDegree=S.card*C.natDegree := by
    rw [natDegree_prod _ _ (fun i _=>hn i)]
    simp_rw [strictFactorShift_TDegree]
    simp
  constructor
  · rw [←hy]
    unfold strictFactorYDegree
    exact natDegree_le_of_dvd (map_dvd Bivariate.swap.toRingHom hd)
      ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp)
  · rw [←ht]
    exact natDegree_le_of_dvd hd hp

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorSwap_coeff
#print axioms Conjectures.Erdos.P931.strictFactorYDegree_le_iff
#print axioms Conjectures.Erdos.P931.strictFactorYDegree_mul
#print axioms Conjectures.Erdos.P931.strictFactorShift_swap
#print axioms Conjectures.Erdos.P931.strictFactorShift_TDegree
#print axioms Conjectures.Erdos.P931.strictFactorShift_YDegree
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedFactorRow_reflect
#print axioms Conjectures.Erdos.P931.strictLateFourTwistedFactorRow_bidegree
#print axioms Conjectures.Erdos.P931.strictFactorShift_product_degree
