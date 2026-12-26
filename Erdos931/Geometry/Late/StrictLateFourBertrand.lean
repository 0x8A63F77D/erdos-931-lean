module
public import Mathlib.NumberTheory.Bertrand
public import Erdos931.Geometry.Late.StrictLateFourAllLengthPrime

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section

/-- The disk inequality permits early classes of size three, so Bertrand
suffices for all large early lengths: Nagura is unnecessary in late four. -/
theorem strictLateFourBertrandPrime (k : ℕ) (hk : 66≤k) :
    ∃ p : ℕ,p.Prime ∧ 36<p ∧ p<k ∧ k≤3*p ∧ 4*(p-1)≤3*(k-1) ∧ 13*k<p*(p-1) := by
  by_cases h : k≤116
  · exact ⟨41,by decide,by omega,by omega,by omega,by omega,by omega⟩
  · obtain ⟨p,hprime,hp,hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (k/3) (by omega)
    have hp39 : 39≤p-1 := by omega
    have hmul := Nat.mul_le_mul_left p hp39
    exact ⟨p,hprime,by omega,by omega,by omega,by omega,by omega⟩

/-- Actual scalar consequence of the nonarchimedean inequality, with
no prime interval hypothesis at all. Uses a finite small range and
mathlib's proved Bertrand postulate. -/
theorem strictLateFour_smallPrime_degree_bertrand (k M D : ℕ) (hk : 25≤k)
    (hM : 0<M) (hlo : (k-1)*M<4*D) (hhi : 3*D<k*M)
    (hDisk : strictSmallPrimeDiskInequality k 4 M D) : 36<M := by
  by_cases h38 : k≤38
  · exact strictLateFour_smallPrime_degree k M D hk h38 hM hlo hhi hDisk
  by_contra! hm
  have h12 : D<12*k := by
    have hh := Nat.mul_le_mul_left k hm
    omega
  by_cases h41 : k≤41
  · have hd29 : 29∣M := strictLateFourPrime_divides k M D 29 hk (by decide)
      (by decide) (by omega) (by omega) (by omega) hlo (by omega) hDisk
    have hm29 : M=29 := by
      obtain ⟨j,hj⟩ := hd29
      omega
    subst M
    have hd23 : 23∣29 := strictLateFourPrime_divides k 29 D 23 hk (by decide)
      (by decide) (by omega) (by omega) (by omega) hlo (by omega) hDisk
    exact (by decide : ¬23∣29) hd23
  by_cases h49 : k≤49
  · have hd29 : 29∣M := strictLateFourPrime_divides k M D 29 hk (by decide)
      (by decide) (by omega) (by omega) (by omega) hlo (by omega) hDisk
    have hd31 : 31∣M := strictLateFourPrime_divides k M D 31 hk (by decide)
      (by decide) (by omega) (by omega) (by omega) hlo (by omega) hDisk
    have hprod := (by decide : Nat.Coprime 29 31).mul_dvd_of_dvd_of_dvd hd29 hd31
    have hle := Nat.le_of_dvd hM hprod
    omega
  by_cases h65 : k≤65
  · have hd37 : 37∣M := strictLateFourPrime_divides k M D 37 hk (by decide)
      (by decide) (by omega) (by omega) (by omega) hlo (by omega) hDisk
    have hle := Nat.le_of_dvd hM hd37
    omega
  · obtain ⟨p,hp,hp36,hpk,hwin,hup,hprod⟩ := strictLateFourBertrandPrime k (by omega)
    have hd : D<p*p := by
      have hh := Nat.mul_le_mul_left p (show p-1≤p by omega)
      omega
    have hz : 3*D>(p-1)*M := by
      have hx := Nat.mul_le_mul_right M hup
      have hy := Nat.mul_lt_mul_of_pos_left hlo (show 0<3 by decide)
      nlinarith only [hx,hy]
    have hr := hDisk p 3 1 hp (by omega) hpk
      (strictThreeSmallClasses_of_box k p 3 (by omega) (by omega) (by omega))
      (strictThreeSmallClasses_of_box 4 p 1 (by decide) (by omega) (by omega))
      (by omega) (by decide) hd (by rw [min_eq_left (show 4≤p by omega)]; exact hz)
    have hm0 : M%p=M := Nat.mod_eq_of_lt (by omega)
    rw [hm0] at hr
    have hle := Nat.mul_le_mul_left (p*(p-1)-k) (show 1≤M by omega)
    simp at hle
    omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourBertrandPrime
#print axioms Conjectures.Erdos.P931.strictLateFour_smallPrime_degree_bertrand
