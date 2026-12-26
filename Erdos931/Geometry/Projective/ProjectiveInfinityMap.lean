module
public import Erdos931.Geometry.Projective.ProjectiveTransportAffine
public import Erdos931.Geometry.Projective.RationalMapRamification

@[expose] public section
namespace Conjectures.Erdos.P931.TripleProjective
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

def infinityMap (f : RatFunc K) (h : pOrder none f < 0) : InfinityPoleMap K where
  map := f
  degree_lt := by
    change -((f.num.natDegree : ℤ)-f.denom.natDegree) < 0 at h
    omega

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_nonConstant (F : InfinityPoleMap K) :
    ∀ c : K, F.map ≠ RatFunc.C c := by
  intro c h
  have e := F.degree_lt
  simp [h] at e

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_pPoles (F : InfinityPoleMap K) :
    pPoles F.map = insert none (finiteLift F.poles) := by
  have h : pOrder none F.map < 0 := by
    change infinityOrder F.map < 0
    unfold infinityOrder RatFunc.intDegree
    have e := F.degree_lt
    omega
  simp only [pPoles, h, ↓reduceIte, InfinityPoleMap.poles]

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_polePart_infty (F : InfinityPoleMap K) :
    polePart none F.map = (F.map.num.natDegree : ℤ) - F.map.denom.natDegree := by
  change max 0 (-(-((F.map.num.natDegree : ℤ)-F.map.denom.natDegree))) = _
  have h := F.degree_lt
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_polePart_finite (F : InfinityPoleMap K) (a : K) (ha : a ∈ F.poles) :
    polePart (some a) F.map = (rootMultiplicity a F.map.denom : ℤ) := by
  have hm := (rootMultiplicity_pos F.map.denom_ne_zero).mpr
    ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp ha))
  have hf : F.map ≠ 0 := by simpa only [map_zero] using infinityMap_nonConstant F 0
  change max 0 (-((rootMultiplicity a F.map.num : ℤ)-rootMultiplicity a F.map.denom)) = _
  rw [numMult_zero F.map hf a hm,Nat.cast_zero,zero_sub,neg_neg,max_eq_right (by positivity)]

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_order_shift (F : InfinityPoleMap K) (c : K) (P : Point K) :
    pOrder P (F.map-RatFunc.C c) =
      pOrder P (algebraMap K[X] (RatFunc K) (F.fiberPoly c)) -
        pOrder P (algebraMap K[X] (RatFunc K) F.map.denom) := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have e : F.map-RatFunc.C c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) / algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly,map_sub,map_mul,RatFunc.algebraMap_C,sub_div,
      mul_div_cancel_right₀ _ hq]
  rw [e,pOrder_div P (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq]

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_pMarks (F : InfinityPoleMap K) (S : Finset K) :
    pMarks F.map S = finiteLift (F.marks S) := by
  ext P
  rw [mem_pMarks _ (infinityMap_nonConstant F)]
  cases P with
  | none =>
    constructor
    · rintro ⟨c,_,hc⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly,F.fiberPoly_degree] at hc
      change 0 < -(F.M : ℤ) - -(F.Q : ℤ) at hc
      unfold InfinityPoleMap.M InfinityPoleMap.Q at hc
      have h := F.degree_lt
      omega
    · intro hc
      exact False.elim (none_not_mem_lift _ hc)
  | some a =>
    rw [some_mem_lift]
    constructor
    · rintro ⟨c,hc,h⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly] at h
      change 0 < (rootMultiplicity a (F.fiberPoly c) : ℤ) - rootMultiplicity a F.map.denom at h
      have hm : 0 < rootMultiplicity a (F.fiberPoly c) := by omega
      exact Finset.mem_biUnion.mpr ⟨c,hc,Multiset.mem_toFinset.mpr
        ((mem_roots (F.fiberPoly_ne_zero c)).mpr ((rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mp hm))⟩
    · intro h
      obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp h
      have he : (F.fiberPoly c).eval a = 0 :=
        (mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha)
      have hd : rootMultiplicity a F.map.denom = 0 :=
        rootMultiplicity_eq_zero (show ¬ F.map.denom.IsRoot a from F.fiber_eval_denom_ne_zero c a he)
      have hm := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr he
      refine ⟨c,hc,?_⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly]
      change 0 < (rootMultiplicity a (F.fiberPoly c) : ℤ) - rootMultiplicity a F.map.denom
      rw [hd,Nat.cast_zero,sub_zero]
      exact_mod_cast hm



end
end Conjectures.Erdos.P931.TripleProjective

#print axioms Conjectures.Erdos.P931.TripleProjective.infinityMap_pPoles
#print axioms Conjectures.Erdos.P931.TripleProjective.infinityMap_pMarks
#print axioms Conjectures.Erdos.P931.TripleProjective.infinityMap_polePart_infty
#print axioms Conjectures.Erdos.P931.TripleProjective.infinityMap_polePart_finite

