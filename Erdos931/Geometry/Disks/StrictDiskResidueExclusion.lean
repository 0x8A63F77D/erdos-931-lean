module
public import Erdos931.Geometry.Disks.StrictDiskPartialFractionsActual
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Conjectures.Erdos.P931
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Genuine rational differential coefficient with at most simple
finite poles and regular differential at infinity. Its first
nonzero Laurent index (coefficient of x^(-m-1)) cannot be divisible by
p if all but at most one actual finite residue are in the prime
field; the missing residue is forced by the zero sum. -/
theorem strictDisk_rational_residue_index (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : RatFunc K) (S : Finset K) (hf : f≠0)
    (hloc : ∀ z,jetOrder (-1) (localRatAlg z f))
    (hout : ∀ z∉S,jetOrder 0 (localRatAlg z f))
    (hr : ∃ b : K,∀ z∈S,z≠b→((localRatAlg z f).coeff (-1))^p=
      (localRatAlg z f).coeff (-1))
    (m : ℕ) (hm : 0<m) (horder : (infRatAlg f).order=(m:ℤ)+1) :
    ¬ p∣m := by
  let r := fun z=>(localRatAlg z f).coeff (-1)
  have hinf : jetOrder 1 (infRatAlg f) := by
    apply jetOrder_of_order
    rw [horder]
    omega
  have he := strictDisk_actual_partialFractions f S hloc hout hinf
  have hall (n : ℕ) : (infRatAlg f).coeff ((n:ℤ)+1)=strictDiskMoment S r n := by
    have hh := congrArg (fun g : RatFunc K=>(infRatAlg g).coeff ((n:ℤ)+1)) he
    exact hh.trans (strictDisk_simpleSum_inf_coeff S r n)
  have hzero : ∀ n<m,strictDiskMoment S r n=0 := by
    intro n hn
    rw [←hall]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    omega
  have hne : strictDiskMoment S r m≠0 := by
    rw [←hall,←horder]
    exact HahnSeries.coeff_order_eq_zero.not.mpr ((map_ne_zero_iff _ infRatAlg_injective).mpr hf)
  have hsum : ∑ z∈S,r z=0 := by
    simpa [strictDiskMoment] using hzero 0 hm
  obtain ⟨b,hb⟩ := hr
  have hr' : ∀ z∈S,(r z)^p=r z := by
    by_cases hz : b∈S
    · exact strictDisk_residue_missing p S r b hz hb hsum
    · exact fun z hz' => hb z hz' (fun h=>hz (h ▸ hz'))
  exact strictDisk_moment_first p S r hr' m hm hzero hne

omit [IsAlgClosed K] [DecidableEq K] in
/-- Select the exponent a modulo p even in wild ramification:
e may be negative, and if p divides d the leading derivative need
not come from the leading coefficient of g. -/
theorem strictDisk_choose_exponent (p : ℕ) [Fact p.Prime] [CharP K p]
    (n d s : ℕ) (e : ℤ) (hn : ¬p∣n) (hs : 2≤s) (hsp : s≤p)
    (he : (e:K)≠0) (het : (d:K)≠0→e=(d:ℤ)) :
    ∃ a : ℕ,1≤a ∧ a≤p-1 ∧ (p:ℤ)∣(s:ℤ)*d-e-(a:ℤ)*n := by
  have hp := (Fact.out : p.Prime).pos
  have hnn : (n:ZMod p)≠0 := fun hz=>hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp hz)
  have hen : (e:ZMod p)≠0 := by
    intro hz
    exact he ((CharP.intCast_eq_zero_iff K p e).mpr
      ((CharP.intCast_eq_zero_iff (ZMod p) p e).mp hz))
  have hnum : (s:ZMod p)*(d:ZMod p)-(e:ZMod p)≠0 := by
    by_cases hd : (d:ZMod p)=0
    · simpa [hd] using neg_ne_zero.mpr hen
    · have hdK : (d:K)≠0 := by
        intro hz
        exact hd ((CharP.cast_eq_zero_iff (ZMod p) p d).mpr
          ((CharP.cast_eq_zero_iff K p d).mp hz))
      rw [het hdK,Int.cast_natCast,←sub_one_mul]
      have hs1 : ((s:ZMod p)-1)≠0 := by
        have hs1 : ((s-1:ℕ):ZMod p)=(s:ZMod p)-1 := by
          rw [Nat.cast_sub (show 1≤s by omega),Nat.cast_one]
        rw [←hs1]
        intro hz
        have hh := (CharP.cast_eq_zero_iff (ZMod p) p (s-1)).mp hz
        have hh' := Nat.le_of_dvd (show 0<s-1 by omega) hh
        omega
      exact mul_ne_zero hs1 hd
  let t : ZMod p := ((s:ZMod p)*(d:ZMod p)-(e:ZMod p))/(n:ZMod p)
  let a := t.val
  have ht : t≠0 := div_ne_zero hnum hnn
  have ha : a<p := ZMod.val_lt t
  have hcast : (a:ZMod p)=t := ZMod.natCast_zmod_val t
  have ha0 : a≠0 := by intro h; rw [h,Nat.cast_zero] at hcast; exact ht hcast.symm
  refine ⟨a,by omega,by omega,?_⟩
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
  push_cast
  rw [hcast]
  change (s:ZMod p)*(d:ZMod p)-(e:ZMod p)-
    (((s:ZMod p)*(d:ZMod p)-(e:ZMod p))/(n:ZMod p))*(n:ZMod p)=0
  rw [div_mul_cancel₀ _ hnn,sub_self]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_rational_residue_index
#print axioms Conjectures.Erdos.P931.strictDisk_choose_exponent
