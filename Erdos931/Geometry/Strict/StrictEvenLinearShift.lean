module
public import Erdos931.Geometry.Strict.StrictEvenLinearRow
public import Erdos931.Geometry.Late.StrictLateFourFactorUpper

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

theorem strictRectTwist_shift (k : ℕ) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (p : StrictShiftIndex n m→K[X]) (i : StrictShiftIndex n m) :
    strictRectTwist k (strictGridShift h a b p) i=
      algebraMap K[X] (RatFunc K) ((X-C b)^(n+1))*
        (strictRatShift h (strictRectTwist k p i)-strictRectTwist k p i) := by
  have hs : i.1.val≤n+1 := by have := i.1.isLt; omega
  unfold strictRectTwist strictGridShift
  rw [mul_comm (strictShiftLayer _ _ _ _ _ _),
    strictShiftLayer_twist (n+1) i.1.val hs h a b (strictAPRootPoly k) (p i) hH,
    map_mul,map_sub,strictRatShift_poly,mul_comm (p i)]

theorem strictRectTwistedRow_shift (k : ℕ) (h a b : K)
    (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
    (p : StrictShiftIndex n m→K[X]) :
    strictRectTwistedRow k (strictGridShift h a b p)=
      C (C (algebraMap K[X] (RatFunc K) ((X-C b)^(n+1))))*
        (strictFactorShift h (strictRectTwistedRow k p)-strictRectTwistedRow k p) := by
  ext s v
  rw [coeff_C_mul,coeff_C_mul,coeff_sub,coeff_sub,strictFactorShift_coeff]
  by_cases hs : s≤n
  · by_cases hv : v<m
    · let i : StrictShiftIndex n m := (⟨s,by omega⟩,⟨v,hv⟩)
      rw [←show i.1.val=s from rfl,←show i.2.val=v from rfl]
      unfold strictRectTwistedRow
      simp only [strictRectRow_coeff]
      exact strictRectTwist_shift k h a b hH p i
    · have hz (r : StrictShiftIndex n m→K[X]) : ((strictRectTwistedRow k r).coeff s).coeff v=0 := by
        by_cases hm : m=0
        · have hzero : strictRectTwistedRow k r=0 := by
            unfold strictRectTwistedRow strictRectRow
            apply Finset.sum_eq_zero
            intro i _
            have := i.2.isLt
            omega
          rw [hzero,coeff_zero,coeff_zero]
        · exact coeff_eq_zero_of_natDegree_lt (((strictFactorYDegree_le_iff _ _).mp
            (strictRectTwistedRow_degree k r).2 s).trans_lt (by omega))
      rw [hz,hz,map_zero,sub_self,mul_zero]
  · have hz (r : StrictShiftIndex n m→K[X]) : ((strictRectTwistedRow k r).coeff s).coeff v=0 := by
      rw [coeff_eq_zero_of_natDegree_lt ((strictRectTwistedRow_degree k r).1.trans_lt (by omega)),coeff_zero]
    rw [hz,hz,map_zero,sub_self,mul_zero]

variable [CharZero K] [DecidableEq K]
omit [CharZero K] in
theorem strictEvenShift_mem (k l M D : ℕ)
    (p : strictEvenSpace (K:=K) k l M D 3) (h : K) (hh : h=2∨h= -2) :
    ∃ r : strictEvenSpace (K:=K) k l M D 0,∃ b : RatFunc K,b≠0 ∧
      strictRectTwistedRow k r.val=C (C b)*
        (strictFactorShift h (strictRectTwistedRow k p.val)-strictRectTwistedRow k p.val) := by
  have htransport (h a b : K)
      (hH : taylor h (strictAPRootPoly k)*(X-C b)=strictAPRootPoly k*(X-C a))
      (hgrid : ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
        strictGridValue (strictGridShift h a b p.val) x y (strictAPResidue k l x y)=0) :
      ∃ r : strictEvenSpace (K:=K) k l M D 0,∃ c : RatFunc K,c≠0 ∧
        strictRectTwistedRow k r.val=C (C c)*
          (strictFactorShift h (strictRectTwistedRow k p.val)-strictRectTwistedRow k p.val) := by
    have hmem : strictGridShift h a b p.val∈strictEvenSpace (K:=K) k l M D 0 := by
      refine ⟨?_,hgrid⟩
      intro i r hr
      change strictEvenCap k l M D i-0≤r at hr
      by_cases hi : strictEvenCap k l M D i≤3
      · have hz : p.val i=0 := by
          ext t
          exact p.property.1 i t (by change strictEvenCap k l M D i-3≤t; omega)
        simp [strictGridShift,strictShiftLayer,hz]
      · exact strictGridShift_cap h a b _ p.val p.property.1 i r
          (by change strictEvenCap k l M D i-3+3≤r; omega)
    exact ⟨⟨_,hmem⟩,algebraMap K[X] (RatFunc K) ((X-C b)^4),
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
        (pow_ne_zero _ (X_sub_C_ne_zero _)),strictRectTwistedRow_shift k h a b hH p.val⟩
  rcases hh with rfl|rfl
  · exact htransport 2 (-(k:K)-1) ((k:K)-1) (strictAPRootPoly_shift_pos k)
      (strictGridShift_AP_pos k l p.val p.property.2)
  · exact htransport (-2) ((k:K)+1) (1-(k:K)) (strictAPRootPoly_shift_neg k)
      (strictGridShift_AP_neg k l p.val p.property.2)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRectTwist_shift
#print axioms Conjectures.Erdos.P931.strictRectTwistedRow_shift
#print axioms Conjectures.Erdos.P931.strictEvenShift_mem
