module
public import Conjectures.Erdos.P931.StrictLateFourBertrand

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section

/-- For short odd late lengths, arbitrary early classes of size at
most three suffice. No Nagura interval theorem is needed. -/
theorem strictOddPrime_divides (k l M D p : ℕ) (hl : 5≤l) (hl9 : l≤9)
    (hp : p.Prime) (hp17 : 17≤p) (hpk : p<k) (hbox : k≤3*p)
    (hwin : 5*(p-1)≤4*(k-1)) (hprod : 9*k<p*(p-1))
    (hD8 : D<8*k) (hlo : (k-1)*M<l*D)
    (hDisk : strictSmallPrimeDiskInequality k l M D) : p∣M := by
  have hD : D<p*p := by
    have hh := Nat.mul_le_mul_left p (show p-1≤p by omega)
    omega
  have hZ : (l-1)*D>(p-1)*M := by
    have he := Nat.mul_le_mul_right l hwin
    have hz := Nat.mul_le_mul_right (k-1) (show 4*l≤5*(l-1) by omega)
    have hh : 5*((p-1)*l)≤5*((l-1)*(k-1)) := by nlinarith only [he,hz]
    have ha : (p-1)*l≤(l-1)*(k-1) := by omega
    have h1 := Nat.mul_le_mul_right M ha
    have h2 := Nat.mul_lt_mul_of_pos_left hlo (show 0<l-1 by omega)
    have hH : l*((p-1)*M)<l*((l-1)*D) := by nlinarith only [h1,h2]
    exact Nat.lt_of_mul_lt_mul_left hH
  have hh := hDisk p 3 1 hp (by omega) hpk
    (strictThreeSmallClasses_of_box k p 3 (by omega) (by omega) hbox)
    (strictThreeSmallClasses_of_box l p 1 (by omega) (by omega) (by omega))
    (by omega) (by omega) hD (by rw [min_eq_left (show l≤p by omega)]; exact hZ)
  have hmod : M%p=0 := by
    by_contra! hz
    have hmul := Nat.mul_le_mul_left (p*(p-1)-k) (show 1≤M%p by omega)
    simp at hmul
    omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- Small M≤64 and D<8k are incompatible with the exact disk
inequality for all short odd lengths and all k≥25. The finite
small range uses fixed prime pairs, and Bertrand supplies the tail. -/
theorem strictOdd_smallPrime_exclusion (k l M D : ℕ) (hk : 25≤k)
    (hl : 5≤l) (hl9 : l≤9) (hM : 0<M) (hM64 : M≤64)
    (hD8 : D<8*k) (hlo : (k-1)*M<l*D)
    (hDisk : strictSmallPrimeDiskInequality k l M D) : False := by
  let good (p : ℕ) := p.Prime ∧ 17≤p ∧ p<k ∧ k≤3*p ∧
    5*(p-1)≤4*(k-1) ∧ 9*k<p*(p-1)
  have hdiv (p : ℕ) (h : good p) : p∣M := by
    obtain ⟨hP,h17,hpk,hbox,hwin,hprod⟩ := h
    exact strictOddPrime_divides k l M D p hl hl9 hP h17 hpk hbox hwin hprod hD8 hlo hDisk
  have hpair (p r : ℕ) (hp : good p) (hr : good r) (hpr : p.Coprime r)
      (hbig : 64<p*r) : False := by
    have hd := hpr.mul_dvd_of_dvd_of_dvd (hdiv p hp) (hdiv r hr)
    have hh := Nat.le_of_dvd hM hd
    omega
  by_cases h30 : k≤30
  · apply hpair 17 19 <;> first | decide | (dsimp [good]; exact ⟨by decide,by omega,by omega,by omega,by omega,by omega⟩)
  by_cases h35 : k≤35
  · apply hpair 19 23 <;> first | decide | (dsimp [good]; exact ⟨by decide,by omega,by omega,by omega,by omega,by omega⟩)
  by_cases h56 : k≤56
  · apply hpair 23 29 <;> first | decide | (dsimp [good]; exact ⟨by decide,by omega,by omega,by omega,by omega,by omega⟩)
  by_cases h83 : k≤83
  · apply hpair 29 31 <;> first | decide | (dsimp [good]; exact ⟨by decide,by omega,by omega,by omega,by omega,by omega⟩)
  by_cases h201 : k≤201
  · have hp : good 67 := by
      exact ⟨by decide,by omega,by omega,by omega,by omega,by omega⟩
    have h := Nat.le_of_dvd hM (hdiv 67 hp)
    omega
  · obtain ⟨p,hP,hloP,hhiP⟩ := Nat.exists_prime_lt_and_le_two_mul (k/3) (by omega)
    have hp : good p := by
      have h27 : 27≤p-1 := by omega
      have hm := Nat.mul_le_mul_left p h27
      exact ⟨hP,by omega,by omega,by omega,by omega,by omega⟩
    have h := Nat.le_of_dvd hM (hdiv p hp)
    omega

/-- A low projection relation yields M≤2q(l−1), and the strict
upper slope then implies D<2qk≤8k; the above prime obstruction
excludes all of it. -/
theorem strictOdd_projection_degree_lower (k l q M D : ℕ) (hk : 25≤k)
    (hl : 5≤l) (hl9 : l≤9) (hq : q≤4) (hM : 0<M)
    (hlo : (k-1)*M<l*D) (hhi : (l-1)*D<k*M)
    (hDisk : strictSmallPrimeDiskInequality k l M D) : 2*q*(l-1)<M := by
  by_contra! hm
  have hm64 : M≤64 := by
    have h := Nat.mul_le_mul (show 2*q≤8 by omega) (show l-1≤8 by omega)
    omega
  have hd : D<8*k := by
    by_contra! hn
    have ha := Nat.mul_le_mul_left (l-1) hn
    have hb := Nat.mul_le_mul_left k hm
    have hc := Nat.mul_le_mul_right ((l-1)*k) (show 2*q≤8 by omega)
    have hd : k*(2*q*(l-1))≤(l-1)*(8*k) := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hc
    omega
  exact strictOdd_smallPrime_exclusion k l M D hk hl hl9 hM hm64 hd hlo hDisk

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddPrime_divides
#print axioms Conjectures.Erdos.P931.strictOdd_smallPrime_exclusion
#print axioms Conjectures.Erdos.P931.strictOdd_projection_degree_lower
