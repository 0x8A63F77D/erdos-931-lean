module
public import Erdos931.Geometry.Disks.StrictDiskTailEndpoints

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem strictDisk_gaussRat_ne_zero (O : ValuationSubring K) (x : K) (r : O.ValueGroup)
    (hr : r≠0) (P Q : K[X]) (hP : P≠0) (hQ : Q≠0) :
    strictDiskGaussRat O x r P Q≠0 :=
  div_ne_zero (strictDisk_gaussPoly_ne_zero O x r hr P hP)
    (strictDisk_gaussPoly_ne_zero O x r hr Q hQ)

/-- Signed-power comparison at a sufficiently small lower endpoint.
The radius ratio exceeds both the reference value and its inverse. -/
theorem strictDisk_lower_sign_algebra (O : ValuationSubring K) (u v w : O.ValueGroup)
    (hv : v≠0) (hw : 1≤w) (hwv : v<w) (hwi : v⁻¹<w)
    (e : ℤ) (he : v=w^e*u) :
    (0<e → u<1) ∧ (e<0 → 1<u) ∧ (e=0 → u=v) := by
  refine ⟨?_,?_,?_⟩
  · intro hpos
    let n := e.toNat
    have hn : 0<n := by dsimp [n]; omega
    have he' : e=(n:ℤ) := by dsimp [n]; omega
    rw [he',zpow_natCast] at he
    by_contra! hu
    have hmul := mul_le_mul_of_nonneg_left hu (show 0≤w^n from zero_le)
    rw [mul_one,←he] at hmul
    exact hwv.not_ge ((le_self_pow₀ hw hn.ne').trans hmul)
  · intro hneg
    let n := (-e).toNat
    have hn : 0<n := by dsimp [n]; omega
    have he' : e=-(n:ℤ) := by dsimp [n]; omega
    have hwn : w^n≠0 := pow_ne_zero _ (zero_lt_one.trans_le hw).ne'
    rw [he',zpow_neg,zpow_natCast] at he
    have hu : u=w^n*v := by rw [he,←mul_assoc,mul_inv_cancel₀ hwn,one_mul]
    have h1 : 1<w*v := by
      have hh := mul_lt_mul_of_pos_right hwi (pos_iff_ne_zero.mpr hv)
      rwa [inv_mul_cancel₀ hv] at hh
    rw [hu]
    exact h1.trans_le (mul_le_mul_of_nonneg_right (le_self_pow₀ hw hn.ne') zero_le)
  · intro hz
    rw [hz,zpow_zero,one_mul] at he
    exact he.symm

/-- On a sufficiently large upper endpoint the actual positive
integer pole-at-infinity slope forces norm>1. -/
theorem strictDisk_upper_sign_algebra (O : ValuationSubring K) (u v w : O.ValueGroup)
    (hv : v≠0) (hw : 1≤w) (hwi : v⁻¹<w)
    (e : ℤ) (he : 0<e) (h : u=w^e*v) : 1<u := by
  let n := e.toNat
  have hn : 0<n := by dsimp [n]; omega
  have he' : e=(n:ℤ) := by dsimp [n]; omega
  rw [he',zpow_natCast] at h
  have h1 : 1<w*v := by
    have hh := mul_lt_mul_of_pos_right hwi (pos_iff_ne_zero.mpr hv)
    rwa [inv_mul_cancel₀ hv] at hh
  rw [h]
  exact h1.trans_le (mul_le_mul_of_nonneg_right (le_self_pow₀ hw hn.ne') zero_le)

def strictDiskSingletonSlope (P Q : K[X]) (x : K) : ℤ :=
  (P.rootMultiplicity x:ℤ)-Q.rootMultiplicity x

/-- All anchors and both maps may use a common sufficiently small
radius cut, after which the precise high/low/constant signs persist. -/
theorem strictDisk_lower_tail_signs (O : ValuationSubring K) (A : Finset K)
    (β : O.ValueGroup) (hβ : 0<β) (hβ1 : β<1)
    (R : O.ValueGroup) (hR : strictDiskLowerRadius O A R)
    (P Q : K[X]) (hPn : P≠0) (hQn : Q≠0)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A) :
    ∃ r0 : O.ValueGroup,strictDiskLowerRadius O A r0 ∧ r0<R ∧
      ∀ x∈A,∀ r : O.ValueGroup,0<r → r ≤ r0 →
        (0<strictDiskSingletonSlope P Q x→strictDiskGaussRat O x r P Q<1) ∧
        (strictDiskSingletonSlope P Q x<0→1<strictDiskGaussRat O x r P Q) ∧
        (strictDiskSingletonSlope P Q x=0→
          strictDiskGaussRat O x r P Q=strictDiskGaussRat O x R P Q) := by
  classical
  let v := fun x=>strictDiskGaussRat O x R P Q
  have hv (x : K) : v x≠0 := strictDisk_gaussRat_ne_zero O x R hR.1.ne' P Q hPn hQn
  let S := ((A.image fun x=>R/v x) ∪ (A.image fun x=>R*v x)) ∪ {R}
  obtain ⟨r0,hr0,hsmall⟩ := strictDisk_finite_lower O β hβ hβ1 S
  have hlt : r0<R := hsmall R (Finset.mem_union_right _ (by simp)) hR.1.ne'
  refine ⟨r0,strictDisk_lowerRadius_anti O A r0 R hR hr0 hlt.le,hlt,?_⟩
  intro x hx r hr hrs
  have hrr : r<R := hrs.trans_lt hlt
  have h1 : r<R/v x :=
    hrs.trans_lt (hsmall _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))) (div_ne_zero hR.1.ne' (hv x)))
  have h2 : r<R*v x :=
    hrs.trans_lt (hsmall _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))) (mul_ne_zero hR.1.ne' (hv x)))
  have hw : 1≤R/r := by rw [le_div_iff₀ hr,one_mul]; exact hrr.le
  have hwv : v x<R/r := by
    rw [lt_div_iff₀ hr]
    have h := (lt_div_iff₀ (pos_iff_ne_zero.mpr (hv x))).mp h1
    rwa [mul_comm]
  have hwi : (v x)⁻¹<R/r := by
    rw [lt_div_iff₀ hr,←div_eq_inv_mul]
    exact (div_lt_iff₀ (pos_iff_ne_zero.mpr (hv x))).mpr h2
  exact strictDisk_lower_sign_algebra O _ _ _ (hv x) hw hwv hwi _
    (strictDisk_lower_tail_slope O A x hx r R hr hrr.le hR P Q hP hQ)

/-- A uniform upper cut forces both positive-infinity-pole maps
strictly above one thereafter.  Again all anchor centres included. -/
theorem strictDisk_upper_tail_signs (O : ValuationSubring K) (A : Finset K)
    (β : O.ValueGroup) (hβ : 0<β) (hβ1 : β<1)
    (R : O.ValueGroup) (hR : strictDiskUpperRadius O A R)
    (P Q : K[X]) (hPn : P≠0) (hQn : Q≠0)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) (hdeg : Q.natDegree<P.natDegree) :
    ∃ s0 : O.ValueGroup,strictDiskUpperRadius O A s0 ∧ R<s0 ∧
      ∀ x∈A,∀ s : O.ValueGroup,s0≤s→1<strictDiskGaussRat O x s P Q := by
  classical
  let v := fun x=>strictDiskGaussRat O x R P Q
  have hv (x : K) : v x≠0 := strictDisk_gaussRat_ne_zero O x R hR.1.ne' P Q hPn hQn
  let S := (A.image fun x=>R/(v x)) ∪ {R}
  obtain ⟨s0,hs0,hbig⟩ := strictDisk_finite_upper O β hβ hβ1 S
  have hlt : R<s0 := hbig R (Finset.mem_union_right _ (by simp))
  refine ⟨s0,strictDisk_upperRadius_mono O A R s0 hR hlt.le,hlt,?_⟩
  intro x hx s hs
  have hRs : R≤s := hlt.le.trans hs
  have h1 : R/v x<s := (hbig _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))).trans_le hs
  have hw : 1≤s/R := by rw [le_div_iff₀ hR.1,one_mul]; exact hRs
  have hwi : (v x)⁻¹<s/R := by
    rw [lt_div_iff₀ hR.1,mul_comm,←div_eq_mul_inv]
    exact h1
  exact strictDisk_upper_sign_algebra O _ _ _ (hv x) hw hwi _ (by omega)
    (strictDisk_upper_tail_slope O A x hx R s hR hRs P Q hP hQ hPs hQs)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_lower_sign_algebra
#print axioms Conjectures.Erdos.P931.strictDisk_upper_sign_algebra
#print axioms Conjectures.Erdos.P931.strictDisk_lower_tail_signs
#print axioms Conjectures.Erdos.P931.strictDisk_upper_tail_signs
