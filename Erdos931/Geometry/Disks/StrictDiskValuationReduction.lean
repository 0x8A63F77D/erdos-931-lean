module
public import Erdos931.Geometry.Disks.StrictDiskCharge
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- The actual integral normalized factor of a root at the unit disc:
inside factors retain a linear term with the residue root; outside
factors have unit constant term and reduce to 1. -/
def strictDiskNormalizedFactor (O : ValuationSubring K) (a : K) : O[X] := by
  classical
  exact if h : a∈O then X-C (⟨a,h⟩:O) else
    1-C (⟨a⁻¹,(O.mem_or_inv_mem a).resolve_left h⟩:O)*X

theorem strictDisk_outside_inverse_residue (O : ValuationSubring K) (a : K) (ha : a∉O) :
    IsLocalRing.residue O (⟨a⁻¹,(O.mem_or_inv_mem a).resolve_left ha⟩:O)=0 := by
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  apply O.coe_mem_nonunits_iff.mp
  exact O.inv_mem_nonunits_iff.mpr (Or.inr ha)

theorem strictDisk_inside_reduces (O : ValuationSubring K) (a : K) (ha : a∈O) :
    (strictDiskNormalizedFactor O a).map (IsLocalRing.residue O)=
      X-C (IsLocalRing.residue O (⟨a,ha⟩:O)) := by
  unfold strictDiskNormalizedFactor
  rw [dite_eq_left ha]
  simp

theorem strictDisk_outside_reduces (O : ValuationSubring K) (a : K) (ha : a∉O) :
    (strictDiskNormalizedFactor O a).map (IsLocalRing.residue O)=1 := by
  unfold strictDiskNormalizedFactor
  rw [dite_eq_right ha]
  simp [strictDisk_outside_inverse_residue O a ha]

theorem strictDisk_factor_reduction_nonzero (O : ValuationSubring K) (a : K) :
    (strictDiskNormalizedFactor O a).map (IsLocalRing.residue O)≠0 := by
  by_cases ha : a∈O
  · rw [strictDisk_inside_reduces O a ha]
    exact X_sub_C_ne_zero _
  · rw [strictDisk_outside_reduces O a ha]
    exact one_ne_zero

theorem strictDisk_factor_lift (O : ValuationSubring K) (a : K) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedFactor O a).map O.subtype=C c*(X-C a) := by
  by_cases ha : a∈O
  · refine ⟨1,one_ne_zero,?_⟩
    unfold strictDiskNormalizedFactor
    rw [dite_eq_left ha]
    simp
  · have ha0 : a≠0 := fun hz=>ha (hz ▸ O.zero_mem)
    refine ⟨-a⁻¹,neg_ne_zero.mpr (inv_ne_zero ha0),?_⟩
    unfold strictDiskNormalizedFactor
    rw [dite_eq_right ha]
    simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,map_C,map_X,
      ValuationSubring.coe_subtype]
    rw [mul_sub,←map_mul,neg_mul,inv_mul_cancel₀ ha0,map_neg]
    simp; ring

/-- The multiset records multiplicity, so merged residue directions
retain all roots, not merely the support. -/
def strictDiskNormalizedProduct (O : ValuationSubring K) (R : Multiset K) : O[X] :=
  (R.map (strictDiskNormalizedFactor O)).prod

def strictDiskReducedProduct (O : ValuationSubring K) (R : Multiset K) :
    (IsLocalRing.ResidueField O)[X] :=
  (strictDiskNormalizedProduct O R).map (IsLocalRing.residue O)

def strictDiskRootIndicator (O : ValuationSubring K) (z : IsLocalRing.ResidueField O)
    (a : K) : ℕ := by
  classical
  exact if h : a∈O then if IsLocalRing.residue O (⟨a,h⟩:O)=z then 1 else 0 else 0

def strictDiskDirectionCount (O : ValuationSubring K) (z : IsLocalRing.ResidueField O)
    (R : Multiset K) : ℕ :=
  (R.map (strictDiskRootIndicator O z)).sum

theorem strictDisk_reduced_cons (O : ValuationSubring K) (a : K) (R : Multiset K) :
    strictDiskReducedProduct O (a::ₘR)=
      (strictDiskNormalizedFactor O a).map (IsLocalRing.residue O)*strictDiskReducedProduct O R := by
  simp [strictDiskReducedProduct,strictDiskNormalizedProduct,Polynomial.map_mul]

theorem strictDisk_reduced_nonzero (O : ValuationSubring K) (R : Multiset K) :
    strictDiskReducedProduct O R≠0 := by
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskReducedProduct,strictDiskNormalizedProduct]
  | cons a R ih =>
    rw [strictDisk_reduced_cons]
    exact mul_ne_zero (strictDisk_factor_reduction_nonzero O a) ih

/-- Exact root multiplicity after actual normalized reduction at the
unit disc, valid for every root multiset and every finite direction. -/
theorem strictDisk_reduced_rootMultiplicity (O : ValuationSubring K)
    (z : IsLocalRing.ResidueField O) (R : Multiset K) :
    rootMultiplicity z (strictDiskReducedProduct O R)=strictDiskDirectionCount O z R := by
  classical
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskReducedProduct,strictDiskNormalizedProduct,strictDiskDirectionCount]
  | cons a R ih =>
    rw [strictDisk_reduced_cons,rootMultiplicity_mul
      (mul_ne_zero (strictDisk_factor_reduction_nonzero O a) (strictDisk_reduced_nonzero O R)),ih]
    change rootMultiplicity z ((strictDiskNormalizedFactor O a).map (IsLocalRing.residue O))+
      strictDiskDirectionCount O z R=_
    unfold strictDiskDirectionCount
    rw [Multiset.map_cons,Multiset.sum_cons]
    congr 1
    unfold strictDiskRootIndicator
    by_cases ha : a∈O
    · rw [strictDisk_inside_reduces O a ha,dite_eq_left ha,rootMultiplicity_X_sub_C]
      by_cases he : IsLocalRing.residue O (⟨a,ha⟩:O)=z
      · simp [he]
      · simp [he,Ne.symm he]
    · rw [strictDisk_outside_reduces O a ha,dite_eq_right ha]
      simp

theorem strictDisk_product_lift (O : ValuationSubring K) (R : Multiset K) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedProduct O R).map O.subtype=
      C c*(R.map fun a=>X-C a).prod := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp [strictDiskNormalizedProduct]⟩
  | cons a R ih =>
    obtain ⟨c,hc,he⟩ := strictDisk_factor_lift O a
    obtain ⟨d,hd,hD⟩ := ih
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    simp only [strictDiskNormalizedProduct,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    change (strictDiskNormalizedFactor O a).map O.subtype*
      (strictDiskNormalizedProduct O R).map O.subtype=_
    rw [he,hD,map_mul]
    ring

/-- Actual split polynomials, not arbitrary chosen root lists: the
normalized model lifts to a nonzero scalar times the original. -/
theorem strictDisk_polynomial_normalize (O : ValuationSubring K) (P : K[X])
    (hP : P≠0) (hs : P.Splits) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedProduct O P.roots).map O.subtype=C c*P := by
  obtain ⟨d,hd,he⟩ := strictDisk_product_lift O P.roots
  refine ⟨d/P.leadingCoeff,div_ne_zero hd (leadingCoeff_ne_zero.mpr hP),?_⟩
  rw [he]
  calc
    _ = C (d/P.leadingCoeff)*(C P.leadingCoeff*(P.roots.map fun a=>X-C a).prod) := by
      rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hP)]
    _ = _ := by rw [←hs.eq_prod_roots]

/-- Ratio reduction cancels common factors without changing the
difference of root multiplicities. -/
def strictDiskReducedRatio (O : ValuationSubring K) (R S : Multiset K) :
    RatFunc (IsLocalRing.ResidueField O) :=
  algebraMap _ _ (strictDiskReducedProduct O R) /
    algebraMap _ _ (strictDiskReducedProduct O S)

theorem strictDisk_reduced_ratio_balance (O : ValuationSubring K) (R S : Multiset K)
    (z : IsLocalRing.ResidueField O) :
    (rootMultiplicity z (strictDiskReducedRatio O R S).num:ℤ)-
      rootMultiplicity z (strictDiskReducedRatio O R S).denom=
      (strictDiskDirectionCount O z R:ℤ)-strictDiskDirectionCount O z S := by
  classical
  let f := strictDiskReducedRatio O R S
  have hR := strictDisk_reduced_nonzero O R
  have hS := strictDisk_reduced_nonzero O S
  have hf : f≠0 := div_ne_zero (RatFunc.algebraMap_ne_zero hR) (RatFunc.algebraMap_ne_zero hS)
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x:=f) hS).mpr rfl
  have hm := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf) hS),
    rootMultiplicity_mul (mul_ne_zero hR (RatFunc.denom_ne_zero f)),
    strictDisk_reduced_rootMultiplicity,strictDisk_reduced_rootMultiplicity] at hm
  change (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom=_
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_outside_inverse_residue
#print axioms Conjectures.Erdos.P931.strictDisk_inside_reduces
#print axioms Conjectures.Erdos.P931.strictDisk_outside_reduces
#print axioms Conjectures.Erdos.P931.strictDisk_factor_reduction_nonzero
#print axioms Conjectures.Erdos.P931.strictDisk_factor_lift
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_cons
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_nonzero
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_rootMultiplicity
#print axioms Conjectures.Erdos.P931.strictDisk_product_lift
#print axioms Conjectures.Erdos.P931.strictDisk_polynomial_normalize
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_ratio_balance
