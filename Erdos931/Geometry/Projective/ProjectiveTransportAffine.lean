module
public import Erdos931.Geometry.Projective.ProjectiveTransportSets

@[expose] public section

/-! Independent affine changes of the target coordinates preserve the
actual pole multiplicities, total degree, and label preimages. -/
namespace Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]

def affine (u v : K) (f : RatFunc K) : RatFunc K :=
  RatFunc.C u * f + RatFunc.C v

omit [DecidableEq K] [IsAlgClosed K] in
theorem affine_nonConstant (u v : K) (hu : u ≠ 0) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) :
    ∀ c : K, affine u v f ≠ RatFunc.C c := by
  intro c h
  apply hf ((c-v)/u)
  apply mul_left_cancel₀ ((_root_.map_ne_zero RatFunc.C).mpr hu)
  calc
    RatFunc.C u * f = RatFunc.C (c-v) := by
      rw [map_sub]
      unfold affine at h
      linear_combination h
    _ = _ := by
      rw [← map_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hu]

omit [DecidableEq K] [IsAlgClosed K] in
theorem affine_sub (u v c : K) (f : RatFunc K) :
    affine u v f - RatFunc.C (u*c+v) = RatFunc.C u * (f-RatFunc.C c) := by
  simp only [affine, map_add, map_mul]
  ring

/- A displayed unreduced affine fraction. Cancellation is handled by
the rational-function order of this fraction, so no claim about its
normalized numerator is assumed. -/
omit [DecidableEq K] [IsAlgClosed K] in
theorem affine_fraction (u v : K) (f : RatFunc K) :
    affine u v f =
      algebraMap K[X] (RatFunc K) (C u * f.num + C v * f.denom) /
        algebraMap K[X] (RatFunc K) f.denom := by
  have h : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  unfold affine
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_add,map_mul,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,
    add_div,mul_div_cancel_right₀ _ h,mul_div_assoc]

omit [DecidableEq K] [IsAlgClosed K] in
theorem pOrder_poly (P : Point K) (p : K[X]) :
    pOrder P (algebraMap K[X] (RatFunc K) p) =
      match P with
      | none => -(p.natDegree : ℤ)
      | some a => rootMultiplicity a p := by
  cases P with
  | none => exact congrArg Neg.neg RatFunc.intDegree_polynomial
  | some a =>
    change ((rootMultiplicity a (RatFunc.num (algebraMap K[X] (RatFunc K) p)) : ℤ) -
      rootMultiplicity a (RatFunc.denom (algebraMap K[X] (RatFunc K) p))) =
      (rootMultiplicity a p : ℤ)
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
    have hm : rootMultiplicity a (1 : K[X]) = 0 := by
      classical
      rw [← count_roots]
      simp
    simp [hm]

/- The pole contribution is unchanged point-by-point. At a pole of the
denominator, its coprime original numerator cannot be cancelled by
a nonzero scalar times itself plus a multiple of the denominator.
At infinity compare the two polynomial degrees. -/
omit [DecidableEq K] [IsAlgClosed K] in
theorem affine_polePart (u v : K) (hu : u ≠ 0) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (P : Point K) :
    polePart P (affine u v f) = polePart P f := by
  let p := C u * f.num + C v * f.denom
  have hf0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have hn : affine u v f ≠ 0 := by simpa only [map_zero] using affine_nonConstant u v hu f hf 0
  have hp : p ≠ 0 := by
    intro h
    have he := affine_fraction u v f
    change affine u v f =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) f.denom at he
    rw [h,map_zero,zero_div] at he
    exact hn he
  have e : pOrder P (affine u v f) =
      pOrder P (algebraMap K[X] (RatFunc K) p) -
        pOrder P (algebraMap K[X] (RatFunc K) f.denom) := by
    rw [affine_fraction]
    exact pOrder_div P (RatFunc.algebraMap_ne_zero hp)
      (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  rw [polePart, polePart, e, pOrder_poly, pOrder_poly]
  cases P with
  | none =>
    change max 0 (-(-(p.natDegree : ℤ) - -(f.denom.natDegree : ℤ))) =
      max 0 (-(-((f.num.natDegree : ℤ)-f.denom.natDegree)))
    by_cases h : f.denom.natDegree < f.num.natDegree
    · have t : (C v * f.denom).natDegree < (C u * f.num).natDegree := by
        rw [natDegree_C_mul hu]
        exact (natDegree_C_mul_le _ _).trans_lt h
      have e : p.natDegree = f.num.natDegree := by
        unfold p
        rw [natDegree_add_eq_left_of_natDegree_lt t,natDegree_C_mul hu]
      rw [e]
      omega
    · have e : p.natDegree ≤ f.denom.natDegree := by
        exact (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans (le_of_not_gt h)) (natDegree_C_mul_le _ _))
      omega
  | some a =>
    change max 0 (-((rootMultiplicity a p : ℤ)-rootMultiplicity a f.denom)) =
      max 0 (-((rootMultiplicity a f.num : ℤ)-rootMultiplicity a f.denom))
    by_cases hd : 0 < rootMultiplicity a f.denom
    · have h0 := numMult_zero f hf0 a hd
      have hden : f.denom.eval a = 0 := (rootMultiplicity_pos f.denom_ne_zero).mp hd
      have hnum : f.num.eval a ≠ 0 := fun h => not_both_eval_zero f a h hden
      have hpn : p.eval a ≠ 0 := by
        simp only [p, eval_add, eval_mul, eval_C, hden, mul_zero, add_zero]
        exact mul_ne_zero hu hnum
      have hpm : rootMultiplicity a p = 0 :=
        rootMultiplicity_eq_zero (show ¬ p.IsRoot a from hpn)
      rw [h0,hpm]
    · have h0 : rootMultiplicity a f.denom = 0 := Nat.eq_zero_of_not_pos hd
      rw [h0,Nat.cast_zero,sub_zero,sub_zero]
      omega

omit [IsAlgClosed K] in
theorem affine_pPoles (u v : K) (hu : u ≠ 0) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) : pPoles (affine u v f) = pPoles f := by
  ext P
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have h1 : affine u v f ≠ 0 := by simpa only [map_zero] using affine_nonConstant u v hu f hf 0
  rw [mem_pPoles _ h1, mem_pPoles _ h0]
  have h := affine_polePart u v hu f hf P
  unfold polePart at h
  omega

theorem affine_pDegree (u v : K) (hu : u ≠ 0) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) : pDegree (affine u v f) = pDegree f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have h1 : affine u v f ≠ 0 := by simpa only [map_zero] using affine_nonConstant u v hu f hf 0
  rw [pDegree_eq_sum _ h1, pDegree_eq_sum _ h0, affine_pPoles u v hu f hf]
  exact Finset.sum_congr rfl (fun P _ => affine_polePart u v hu f hf P)

/- Affinely transform the finite target set by the same actual
independent affine map as the rational function itself. -/
omit [IsAlgClosed K] in
theorem affine_pMarks (u v : K) (hu : u ≠ 0) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (S : Finset K) :
    pMarks (affine u v f) (S.image (fun c => u*c+v)) = pMarks f S := by
  ext P
  rw [mem_pMarks _ (affine_nonConstant u v hu f hf), mem_pMarks _ hf]
  have he (c : K) : pOrder P (affine u v f - RatFunc.C (u*c+v)) =
      pOrder P (f-RatFunc.C c) := by
    rw [affine_sub, pOrder_mul P ((_root_.map_ne_zero RatFunc.C).mpr hu)
      (sub_ne_zero.mpr (hf c)), pOrder_const, zero_add]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨j,hj,(he j) ▸ h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨u*c+v,Finset.mem_image.mpr ⟨c,hc,rfl⟩,(he c).symm ▸ h⟩

#print axioms affine_polePart
#print axioms affine_pPoles
#print axioms affine_pDegree
#print axioms affine_pMarks
end
end Conjectures.Erdos.P931.ProjectiveTransport

