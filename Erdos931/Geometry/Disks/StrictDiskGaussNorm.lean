module
public import Erdos931.Geometry.Disks.StrictDiskNormalizePair

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictDiskDist (O : ValuationSubring K) (x y : K) : O.ValueGroup :=
  O.valuation (x-y)

/-- The actual ultrametric distance, over an arbitrary value group. -/
theorem strictDisk_dist_triangle (O : ValuationSubring K) (x y z : K) :
    strictDiskDist O x z≤max (strictDiskDist O x y) (strictDiskDist O y z) := by
  unfold strictDiskDist
  rw [show x-z=(x-y)+(y-z) by ring]
  exact map_add_le_max _ _ _

theorem strictDisk_dist_symm (O : ValuationSubring K) (x y : K) :
    strictDiskDist O x y=strictDiskDist O y x := by
  unfold strictDiskDist
  rw [show x-y= -(y-x) by ring,O.valuation.map_neg]

/-- A change of center within a closed disc leaves both the disc and
every Gauss factor max(radius,distance) unchanged. -/
theorem strictDisk_rebase_factor (O : ValuationSubring K) (x y z : K) (r : O.ValueGroup)
    (h : strictDiskDist O x y≤r) :
    max r (strictDiskDist O x z)=max r (strictDiskDist O y z) := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply (strictDisk_dist_triangle O x y z).trans
    exact max_le (h.trans (le_max_left _ _)) (le_max_right _ _)
  · apply max_le (le_max_left _ _)
    apply (strictDisk_dist_triangle O y x z).trans
    rw [strictDisk_dist_symm O y x]
    exact max_le (h.trans (le_max_left _ _)) (le_max_right _ _)

def strictDiskGaussProd (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (R : Multiset K) : O.ValueGroup :=
  (R.map fun a=>max r (strictDiskDist O x a)).prod

def strictDiskGaussPoly (O : ValuationSubring K) (x : K) (r : O.ValueGroup) (P : K[X]) :
    O.ValueGroup :=
  O.valuation P.leadingCoeff*strictDiskGaussProd O x r P.roots

def strictDiskUnitNorm (O : ValuationSubring K) (P : K[X]) : O.ValueGroup :=
  O.valuation P.leadingCoeff*(P.roots.map fun a=>max 1 (O.valuation a)).prod

theorem strictDisk_gaussProd_ne_zero (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (hr : r≠0) (R : Multiset K) : strictDiskGaussProd O x r R≠0 := by
  unfold strictDiskGaussProd
  apply Multiset.prod_ne_zero
  intro ha
  obtain ⟨b,hb,he⟩ := Multiset.mem_map.mp ha
  have hh : 0<r := pos_iff_ne_zero.mpr hr
  exact (hh.trans_le (le_max_left _ _)).ne' he

theorem strictDisk_gaussPoly_ne_zero (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (hr : r≠0) (P : K[X]) (hP : P≠0) : strictDiskGaussPoly O x r P≠0 := by
  unfold strictDiskGaussPoly
  exact mul_ne_zero (O.valuation.ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hP))
    (strictDisk_gaussProd_ne_zero O x r hr P.roots)

theorem strictDisk_gaussPoly_rebase (O : ValuationSubring K) (x y : K) (r : O.ValueGroup)
    (h : strictDiskDist O x y≤r) (P : K[X]) :
    strictDiskGaussPoly O x r P=strictDiskGaussPoly O y r P := by
  unfold strictDiskGaussPoly strictDiskGaussProd
  simp_rw [strictDisk_rebase_factor O x y _ r h]

/-- Exact valuation of the actual normalizing scalar of each root
factor at the unit disc. -/
theorem strictDisk_factor_scale_value (O : ValuationSubring K) (a : K) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedFactor O a).map O.subtype=C c*(X-C a) ∧
      O.valuation c=(max 1 (O.valuation a))⁻¹ := by
  by_cases ha : a∈O
  · refine ⟨1,one_ne_zero,?_,?_⟩
    · unfold strictDiskNormalizedFactor
      rw [dite_eq_left ha]
      simp
    · rw [max_eq_left ((O.valuation_le_one_iff a).mpr ha)]
      simp
  · have ha0 : a≠0 := fun hz=>ha (hz ▸ O.zero_mem)
    refine ⟨-a⁻¹,neg_ne_zero.mpr (inv_ne_zero ha0),?_,?_⟩
    · unfold strictDiskNormalizedFactor
      rw [dite_eq_right ha]
      simp only [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,map_C,map_X,
        ValuationSubring.coe_subtype]
      rw [mul_sub,←map_mul,neg_mul,inv_mul_cancel₀ ha0,map_neg]
      simp; ring
    · have ht : 1<O.valuation a := lt_of_not_ge (fun h=>ha ((O.valuation_le_one_iff a).mp h))
      rw [max_eq_right ht.le,O.valuation.map_neg,map_inv₀]

theorem strictDisk_product_scale_value (O : ValuationSubring K) (R : Multiset K) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedProduct O R).map O.subtype=
      C c*(R.map fun a=>X-C a).prod ∧
      O.valuation c=((R.map fun a=>max 1 (O.valuation a)).prod)⁻¹ := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp [strictDiskNormalizedProduct],by simp⟩
  | cons a R ih =>
    obtain ⟨c,hc,he,hcv⟩ := strictDisk_factor_scale_value O a
    obtain ⟨d,hd,hD,hdv⟩ := ih
    refine ⟨c*d,mul_ne_zero hc hd,?_,?_⟩
    · simp only [strictDiskNormalizedProduct,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
      change (strictDiskNormalizedFactor O a).map O.subtype*(strictDiskNormalizedProduct O R).map O.subtype=_
      rw [he,hD,map_mul]
      ring
    · rw [map_mul,hcv,hdv,Multiset.map_cons,Multiset.prod_cons,mul_inv_rev,mul_comm]

/-- The Gauss norm formula is genuinely the reciprocal valuation of a
scalar putting the polynomial in the valuation ring with nonzero
reduction, not an ad hoc numerical proxy. -/
theorem strictDisk_unit_norm_realization (O : ValuationSubring K) (P : K[X])
    (hP : P≠0) (hs : P.Splits) :
    ∃ c : K,c≠0 ∧ (strictDiskNormalizedProduct O P.roots).map O.subtype=C c*P ∧
      O.valuation c=(strictDiskUnitNorm O P)⁻¹ := by
  obtain ⟨d,hd,he,hdv⟩ := strictDisk_product_scale_value O P.roots
  have hl := leadingCoeff_ne_zero.mpr hP
  refine ⟨d/P.leadingCoeff,div_ne_zero hd hl,?_,?_⟩
  · rw [he]
    calc
      _ = C (d/P.leadingCoeff)*(C P.leadingCoeff*(P.roots.map fun a=>X-C a).prod) := by
        rw [←mul_assoc,←map_mul,div_mul_cancel₀ _ hl]
      _ = _ := by rw [←hs.eq_prod_roots]
  · unfold strictDiskUnitNorm
    rw [map_div₀,hdv,mul_inv_rev,div_eq_mul_inv]

/-- Norm under the actual affine coordinate t=x+lambda*u. The
factor distance formula is exact, after accounting for the transformed
leading coefficient and every original root multiplicity. -/
theorem strictDisk_affine_norm (O : ValuationSubring K) (P : K[X]) (_hP : P≠0)
    (hs : P.Splits) (x τ : K) (hτ : τ≠0) :
    strictDiskUnitNorm O (P.comp (C τ*X+C x))=
      strictDiskGaussPoly O x (O.valuation τ) P := by
  let L : K[X] := C τ*X+C x
  let Q := P.comp L
  have hL : L.natDegree=1 := by simp [L,hτ]
  have hLc : L.leadingCoeff=τ := by
    rw [leadingCoeff, hL]
    simp [L]
  have hroots : Q.roots.map (fun u=>τ*u+x)=P.roots :=
    map_roots_comp_C_mul_X_add_C P τ x hτ.isUnit
  have hcard : Q.roots.card=P.natDegree := by
    have he := congrArg Multiset.card hroots
    rw [Multiset.card_map] at he
    exact he.trans hs.natDegree_eq_card_roots.symm
  have heq : strictDiskGaussProd O x (O.valuation τ) P.roots=
      (O.valuation τ)^P.natDegree*(Q.roots.map fun u=>max 1 (O.valuation u)).prod := by
    unfold strictDiskGaussProd
    rw [←hroots,Multiset.map_map]
    have he (u : K) : max (O.valuation τ) (strictDiskDist O x (τ*u+x))=
        O.valuation τ*max 1 (O.valuation u) := by
      unfold strictDiskDist
      rw [show x-(τ*u+x)= -(τ*u) by ring,O.valuation.map_neg,map_mul]
      by_cases hu : O.valuation u≤1
      · have he : O.valuation τ*O.valuation u≤O.valuation τ := by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hu (show 0≤O.valuation τ from zero_le))
        rw [max_eq_left he,max_eq_left hu,mul_one]
      · have hu' : 1≤O.valuation u := le_of_lt (lt_of_not_ge hu)
        have he : O.valuation τ≤O.valuation τ*O.valuation u := by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hu' (show 0≤O.valuation τ from zero_le))
        rw [max_eq_right he,max_eq_right hu']
    change (Q.roots.map fun u=>max (O.valuation τ) (strictDiskDist O x (τ*u+x))).prod=_
    rw [show (fun u=>max (O.valuation τ) (strictDiskDist O x (τ*u+x))) =
      (fun u=>O.valuation τ*max 1 (O.valuation u)) from funext he]
    rw [Multiset.prod_map_mul]
    congr 1
    simp [hcard]
  change O.valuation Q.leadingCoeff*(Q.roots.map fun u=>max 1 (O.valuation u)).prod=_
  unfold strictDiskGaussPoly
  rw [heq]
  have hlead : Q.leadingCoeff=P.leadingCoeff*τ^P.natDegree := by
    change (P.comp L).leadingCoeff=_
    rw [leadingCoeff_comp (by omega : L.natDegree≠0),hLc]
  rw [hlead,map_mul,map_pow,mul_assoc]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_dist_triangle
#print axioms Conjectures.Erdos.P931.strictDisk_dist_symm
#print axioms Conjectures.Erdos.P931.strictDisk_rebase_factor
#print axioms Conjectures.Erdos.P931.strictDisk_gaussProd_ne_zero
#print axioms Conjectures.Erdos.P931.strictDisk_gaussPoly_ne_zero
#print axioms Conjectures.Erdos.P931.strictDisk_gaussPoly_rebase
#print axioms Conjectures.Erdos.P931.strictDisk_factor_scale_value
#print axioms Conjectures.Erdos.P931.strictDisk_product_scale_value
#print axioms Conjectures.Erdos.P931.strictDisk_unit_norm_realization
#print axioms Conjectures.Erdos.P931.strictDisk_affine_norm
