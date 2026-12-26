module
public import Erdos931.Geometry.Disks.StrictDiskValuationReduction

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- An integral coefficient with nonzero residue has integral inverse.
This is the valuation-subring version of the unit-norm test. -/
theorem strictDisk_unit_inverse_mem (O : ValuationSubring K) (a : O)
    (ha : IsLocalRing.residue O a≠0) : (a:K)⁻¹∈O := by
  by_contra h
  have he := O.mem_nonunits_iff_or.mpr (Or.inr h : (a:K)=0 ∨ (a:K)⁻¹∉O)
  exact ha ((IsLocalRing.residue_eq_zero_iff a).mpr (O.coe_mem_nonunits_iff.mp he))

/-- If two integral polynomials with nonzero reduction are proportional
over the fraction field, the multiplier is actually an integral unit. -/
theorem strictDisk_scale_mem (O : ValuationSubring K) (P Q : O[X]) (c : K)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (he : P.map O.subtype=C c*Q.map O.subtype) : c∈O := by
  have hh : ∃ j,(Q.map (IsLocalRing.residue O)).coeff j≠0 := by
    by_contra! h
    apply hQ
    ext j
    rw [h,coeff_zero]
  obtain ⟨j,hj⟩ := hh
  rw [coeff_map] at hj
  have hi := strictDisk_unit_inverse_mem O (Q.coeff j) hj
  have hcoeff := congrArg (fun p : K[X]=>p.coeff j) he
  rw [coeff_map,coeff_C_mul,coeff_map] at hcoeff
  change (P.coeff j:K)=c*(Q.coeff j:K) at hcoeff
  have h0 : (Q.coeff j:K)≠0 := by
    intro h
    have h' : Q.coeff j=0 := Subtype.ext h
    exact hj (by rw [h',map_zero])
  have hc : c=(P.coeff j:K)*(Q.coeff j:K)⁻¹ := by
    rw [hcoeff,mul_assoc,mul_inv_cancel₀ h0,mul_one]
  rw [hc]
  exact O.mul_mem _ _ (P.coeff j).property hi

theorem strictDisk_scale_reductions (O : ValuationSubring K) (P Q : O[X]) (c : K)
    (hP : P.map (IsLocalRing.residue O)≠0) (hQ : Q.map (IsLocalRing.residue O)≠0)
    (he : P.map O.subtype=C c*Q.map O.subtype) :
    ∃ z : IsLocalRing.ResidueField O,z≠0 ∧
      P.map (IsLocalRing.residue O)=C z*Q.map (IsLocalRing.residue O) := by
  have hc := strictDisk_scale_mem O P Q c hQ he
  let u : O := ⟨c,hc⟩
  have hPQ : P=C u*Q := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    simp only [Polynomial.map_mul,map_C]
    exact he
  refine ⟨IsLocalRing.residue O u,?_,?_⟩
  · intro hz
    apply hP
    rw [hPQ,Polynomial.map_mul,map_C,hz,C_0,zero_mul]
  · rw [hPQ,Polynomial.map_mul,map_C]

/-- The true finite-direction root count for any integral normalized
polynomial with nonzero reduction. This verifies one disk's precise
root transfer, not just the specifically chosen factor product. -/
theorem strictDisk_actual_polynomial_count (O : ValuationSubring K) (P : O[X])
    (hP : P.map (IsLocalRing.residue O)≠0) (hs : (P.map O.subtype).Splits)
    (z : IsLocalRing.ResidueField O) :
    rootMultiplicity z (P.map (IsLocalRing.residue O))=
      strictDiskDirectionCount O z (P.map O.subtype).roots := by
  have h0 : P.map O.subtype≠0 := by
    intro hz
    have hp : P=0 := (Polynomial.map_eq_zero_iff Subtype.val_injective).mp hz
    exact hP (by rw [hp,Polynomial.map_zero])
  let Q := strictDiskNormalizedProduct O (P.map O.subtype).roots
  obtain ⟨d,hd,he⟩ := strictDisk_polynomial_normalize O (P.map O.subtype) h0 hs
  have hQ : Q.map (IsLocalRing.residue O)≠0 := strictDisk_reduced_nonzero O _
  change Q.map O.subtype=C d*P.map O.subtype at he
  obtain ⟨c,hc,he'⟩ := strictDisk_scale_reductions O Q P d hQ hP he
  have hm : rootMultiplicity z (Q.map (IsLocalRing.residue O))=
      rootMultiplicity z (P.map (IsLocalRing.residue O)) := by
    rw [he',rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hP),
      rootMultiplicity_C,zero_add]
  rw [←hm]
  exact strictDisk_reduced_rootMultiplicity O z _

/-- Cancellation of genuine reduced numerator/denominator preserves
the local difference of root multiplicities. -/
theorem strictDisk_actual_ratio_balance (O : ValuationSubring K) (P Q : O[X])
    (hP : P.map (IsLocalRing.residue O)≠0) (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hsP : (P.map O.subtype).Splits) (hsQ : (Q.map O.subtype).Splits)
    (z : IsLocalRing.ResidueField O) :
    let f : RatFunc (IsLocalRing.ResidueField O):=
      algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O))
    (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom=
      (strictDiskDirectionCount O z (P.map O.subtype).roots:ℤ)-
      strictDiskDirectionCount O z (Q.map O.subtype).roots := by
  classical
  dsimp only
  let f : RatFunc (IsLocalRing.ResidueField O):=
    algebraMap _ _ (P.map (IsLocalRing.residue O)) /
    algebraMap _ _ (Q.map (IsLocalRing.residue O))
  change (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom=_
  have hf : f≠0 := div_ne_zero (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ)
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x:=f) hQ).mpr rfl
  have hm := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf) hQ),
    rootMultiplicity_mul (mul_ne_zero hP (RatFunc.denom_ne_zero f)),
    strictDisk_actual_polynomial_count O Q hQ hsQ,
    strictDisk_actual_polynomial_count O P hP hsP] at hm
  omega

/-- Exact finite directions for the function A-i at a boundary:
subtract the integral label before reduction and cancel common
factors only afterwards. -/
theorem strictDisk_actual_fiber_balance (O : ValuationSubring K) (P Q : O[X])
    (i : O) (hP : (P-C i*Q).map (IsLocalRing.residue O)≠0)
    (hQ : Q.map (IsLocalRing.residue O)≠0)
    (hsP : ((P-C i*Q).map O.subtype).Splits) (hsQ : (Q.map O.subtype).Splits)
    (z : IsLocalRing.ResidueField O) :
    let f : RatFunc (IsLocalRing.ResidueField O):=
      algebraMap _ _ (P.map (IsLocalRing.residue O)) /
      algebraMap _ _ (Q.map (IsLocalRing.residue O)) -
      RatFunc.C (IsLocalRing.residue O i)
    (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom=
      (strictDiskDirectionCount O z ((P-C i*Q).map O.subtype).roots:ℤ)-
      strictDiskDirectionCount O z (Q.map O.subtype).roots := by
  dsimp only
  have he :
      algebraMap _ (RatFunc (IsLocalRing.ResidueField O)) ((P-C i*Q).map (IsLocalRing.residue O)) /
        algebraMap _ _ (Q.map (IsLocalRing.residue O)) =
      algebraMap _ _ (P.map (IsLocalRing.residue O)) /
        algebraMap _ _ (Q.map (IsLocalRing.residue O)) - RatFunc.C (IsLocalRing.residue O i) := by
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_sub,map_mul,RatFunc.algebraMap_C,
      sub_div,mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hQ)]
  rw [←he]
  exact strictDisk_actual_ratio_balance O (P-C i*Q) Q hP hQ hsP hsQ z

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_unit_inverse_mem
#print axioms Conjectures.Erdos.P931.strictDisk_scale_mem
#print axioms Conjectures.Erdos.P931.strictDisk_scale_reductions
#print axioms Conjectures.Erdos.P931.strictDisk_actual_polynomial_count
#print axioms Conjectures.Erdos.P931.strictDisk_actual_ratio_balance
#print axioms Conjectures.Erdos.P931.strictDisk_actual_fiber_balance
