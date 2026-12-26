module
public import Erdos931.Geometry.Disks.StrictDiskGaussNorm

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def strictDiskInnerCount (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (R : Multiset K) : ℕ := by
  classical
  exact (R.filter fun a=>strictDiskDist O x a≤r).card

/-- On an actual annulus with no root distances strictly between its
endpoint radii, the Gauss product changes by the radius ratio raised to
the number of original roots on the inner side, counted with multiplicity. -/
theorem strictDisk_gaussProd_slope (O : ValuationSubring K) (x : K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s) (R : Multiset K)
    (hg : ∀ a∈R,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a) :
    strictDiskGaussProd O x s R=
      (s/r)^(strictDiskInnerCount O x r R)*strictDiskGaussProd O x r R := by
  classical
  induction R using Multiset.induction_on with
  | empty => simp [strictDiskGaussProd,strictDiskInnerCount]
  | cons a R ih =>
    have hR : ∀ b∈R,strictDiskDist O x b≤r ∨ s≤strictDiskDist O x b :=
      fun b hb=>hg b (Multiset.mem_cons_of_mem hb)
    have he := ih hR
    by_cases ha : strictDiskDist O x a≤r
    · have has := ha.trans hrs
      simp only [strictDiskGaussProd,Multiset.map_cons,Multiset.prod_cons,
        max_eq_left has,max_eq_left ha,strictDiskInnerCount,Multiset.filter_cons,ite_eq_left ha,Multiset.singleton_add,
        Multiset.card_cons,pow_succ] at *
      rw [he]
      calc
        _ = ((s/r)*r)*((s/r)^((Multiset.filter (fun b=>strictDiskDist O x b≤r) R).card) *
           (Multiset.map (fun b=>max r (strictDiskDist O x b)) R).prod) := by
            rw [div_mul_cancel₀ _ hr]
        _ = _ := by ac_rfl
    · have has := (hg a (Multiset.mem_cons_self _ _)).resolve_left ha
      have har := hrs.trans has
      simp only [strictDiskGaussProd,Multiset.map_cons,Multiset.prod_cons,
        max_eq_right has,max_eq_right har,strictDiskInnerCount,Multiset.filter_cons,ite_eq_right ha,Multiset.zero_add] at *
      rw [he]
      ac_rfl

theorem strictDisk_gaussPoly_slope (O : ValuationSubring K) (x : K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s) (P : K[X])
    (hg : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a) :
    strictDiskGaussPoly O x s P=
      (s/r)^(strictDiskInnerCount O x r P.roots)*strictDiskGaussPoly O x r P := by
  unfold strictDiskGaussPoly
  rw [strictDisk_gaussProd_slope O x r s hr hrs P.roots hg]
  ac_rfl

def strictDiskGaussRat (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (P Q : K[X]) : O.ValueGroup :=
  strictDiskGaussPoly O x r P / strictDiskGaussPoly O x r Q

/-- For the actual rational function the numerator and denominator
slopes subtract; this is a signed integral slope in the original value
group, requiring no real logarithm or rank-one assumption. -/
theorem strictDisk_gaussRat_slope (O : ValuationSubring K) (x : K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r≤s) (P Q : K[X])
    (hP : ∀ a∈P.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a)
    (hQ : ∀ a∈Q.roots,strictDiskDist O x a≤r ∨ s≤strictDiskDist O x a) :
    strictDiskGaussRat O x s P Q=
      (s/r)^((strictDiskInnerCount O x r P.roots : ℤ) -
        (strictDiskInnerCount O x r Q.roots : ℤ))*strictDiskGaussRat O x r P Q := by
  have hs : s≠0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hr) hrs).ne'
  unfold strictDiskGaussRat
  rw [strictDisk_gaussPoly_slope O x r s hr hrs P hP,
      strictDisk_gaussPoly_slope O x r s hr hrs Q hQ,mul_div_mul_comm,
      zpow_sub₀ (div_ne_zero hs hr),zpow_natCast,zpow_natCast]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_gaussProd_slope
#print axioms Conjectures.Erdos.P931.strictDisk_gaussPoly_slope
#print axioms Conjectures.Erdos.P931.strictDisk_gaussRat_slope
