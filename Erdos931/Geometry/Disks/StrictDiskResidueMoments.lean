module
public import Erdos931.Geometry.Disks.StrictDiskInseparable
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

namespace Conjectures.Erdos.P931
open scoped BigOperators PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- The exact moments of an actual finite simple-pole residue sum. -/
def strictDiskMoment (S : Finset K) (r : K→K) (n : ℕ) : K :=
  ∑ z∈S,r z*z^n

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem strictDisk_moment_frobenius (S : Finset K) (r : K→K)
    (hr : ∀ z∈S,(r z)^p=r z) (n : ℕ) :
    (strictDiskMoment S r n)^p=strictDiskMoment S r (p*n) := by
  unfold strictDiskMoment
  rw [sum_pow_char]
  apply Finset.sum_congr rfl
  intro z hz
  rw [mul_pow,hr z hz,←pow_mul,mul_comm n p]

/-- A missing residue is forced into the prime field by the zero sum of
all residues, even if the other residues vanish.  The fixed-field
identity c^p=c is all that the moment argument needs. -/
theorem strictDisk_residue_missing (S : Finset K) (r : K→K) (b : K) (hb : b∈S)
    (hr : ∀ z∈S,z≠b→(r z)^p=r z) (hS : ∑ z∈S,r z=0) :
    ∀ z∈S,(r z)^p=r z := by
  classical
  intro z hz
  by_cases he : z=b
  · subst z
    have hsum : (∑ z∈S.erase b,r z) + r b=0 := by
      rw [Finset.sum_erase_add _ _ hb]
      exact hS
    have he : r b= -(∑ z∈S.erase b,r z) := by linear_combination hsum
    have hfixed : (∑ z∈S.erase b,r z)^p=∑ z∈S.erase b,r z := by
      rw [sum_pow_char]
      apply Finset.sum_congr rfl
      intro z hz
      exact hr z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1
    calc
      _ = frobenius K p (-(∑ z∈S.erase b,r z)) := by rw [frobenius_def,←he]
      _ = _ := by rw [map_neg,frobenius_def,hfixed,←he]
  · exact hr z hz he

/-- The first positive nonzero moment cannot be divisible by p. -/
theorem strictDisk_moment_first (S : Finset K) (r : K→K)
    (hr : ∀ z∈S,(r z)^p=r z) (m : ℕ) (hm : 0<m)
    (hzero : ∀ n<m,strictDiskMoment S r n=0) (hne : strictDiskMoment S r m≠0) :
    ¬ p∣m := by
  rintro ⟨n,rfl⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hpn : 0<n := by
    by_contra! h
    have hn : n=0 := by omega
    simp [hn] at hm
  have hlt : n<p*n := by
    simpa using Nat.mul_lt_mul_of_pos_right hp hpn
  apply hne
  rw [←strictDisk_moment_frobenius p S r hr n,hzero n hlt]
  exact zero_pow (Fact.out : p.Prime).ne_zero

/-- The geometric power series in the inverse local parameter. -/
def strictDiskGeo (z : K) : K⟦X⟧ := PowerSeries.mk fun n=>z^n

omit [Fact p.Prime] [CharP K p] in
theorem strictDisk_geo_mul (z : K) :
    (1-PowerSeries.C z*PowerSeries.X)*strictDiskGeo z=1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp [strictDiskGeo]
  | succ n =>
    simp [strictDiskGeo,PowerSeries.coeff_succ_X_mul,pow_succ,mul_comm]

def strictDiskMomentSeries (S : Finset K) (r : K→K) : K⟦X⟧ :=
  ∑ z∈S,PowerSeries.C (r z)*strictDiskGeo z

omit [Fact p.Prime] [CharP K p] in
theorem strictDisk_momentSeries_coeff (S : Finset K) (r : K→K) (n : ℕ) :
    PowerSeries.coeff n (strictDiskMomentSeries S r)=strictDiskMoment S r n := by
  simp [strictDiskMomentSeries,strictDiskMoment,strictDiskGeo,map_sum,PowerSeries.coeff_C_mul]

/-- Clearing the simple fractions in the inverse coordinate exactly,
not merely up to a truncated series. -/
def strictDiskPartialDen (S : Finset K) : K⟦X⟧ :=
  ∏ z∈S,(1-PowerSeries.C z*PowerSeries.X)

def strictDiskPartialNum [DecidableEq K] (S : Finset K) (r : K→K) : K⟦X⟧ :=
  ∑ z∈S,PowerSeries.C (r z)*
    ∏ w∈S.erase z,(1-PowerSeries.C w*PowerSeries.X)

omit [Fact p.Prime] [CharP K p] in
theorem strictDisk_partialIdentity [DecidableEq K] (S : Finset K) (r : K→K) :
    strictDiskPartialDen S*strictDiskMomentSeries S r=strictDiskPartialNum S r := by
  unfold strictDiskPartialDen strictDiskMomentSeries strictDiskPartialNum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [←Finset.mul_prod_erase _ _ hz]
  calc
    _ = PowerSeries.C (r z)*(∏ w∈S.erase z,(1-PowerSeries.C w*PowerSeries.X))*
      ((1-PowerSeries.C z*PowerSeries.X)*strictDiskGeo z) := by ring
    _ = _ := by rw [strictDisk_geo_mul,mul_one]

omit [Fact p.Prime] [CharP K p] in
theorem strictDisk_partialDen_order (S : Finset K) :
    (strictDiskPartialDen S).order=0 := by
  change _=((0:ℕ):ENat)
  rw [PowerSeries.order_eq_nat]
  constructor
  · simp [strictDiskPartialDen,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_prod]
  · intro i hi
    omega

/-- Actual cleared simple-fraction expression: any nonzero regular
rational coefficient whose residue sum has each simple residue in the
prime field has initial positive index not divisible by p.  The
equality is a full power-series identity, not a finite sample. -/
theorem strictDisk_partialNum_order_not_dvd [DecidableEq K] (S : Finset K) (r : K→K)
    (hr : ∀ z∈S,(r z)^p=r z) (m : ℕ) (hm : 0<m)
    (horder : (strictDiskPartialNum S r).order=m) : ¬p∣m := by
  rw [←strictDisk_partialIdentity,PowerSeries.order_mul,strictDisk_partialDen_order,zero_add] at horder
  rw [PowerSeries.order_eq_nat] at horder
  apply strictDisk_moment_first p S r hr m hm
  · intro n hn
    rw [←strictDisk_momentSeries_coeff]
    exact horder.2 n hn
  · rw [←strictDisk_momentSeries_coeff]
    exact horder.1

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_moment_frobenius
#print axioms Conjectures.Erdos.P931.strictDisk_residue_missing
#print axioms Conjectures.Erdos.P931.strictDisk_moment_first
#print axioms Conjectures.Erdos.P931.strictDisk_geo_mul
#print axioms Conjectures.Erdos.P931.strictDisk_momentSeries_coeff
#print axioms Conjectures.Erdos.P931.strictDisk_partialIdentity
#print axioms Conjectures.Erdos.P931.strictDisk_partialDen_order
#print axioms Conjectures.Erdos.P931.strictDisk_partialNum_order_not_dvd
