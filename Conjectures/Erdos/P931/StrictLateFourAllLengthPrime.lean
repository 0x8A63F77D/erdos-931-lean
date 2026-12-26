module
public import Conjectures.Erdos.P931.StrictLateFourSmallPrime

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section

/-- A late-four prime having three singleton classes on both sides
forces divisibility when its disk loss exceeds the late degree. -/
theorem strictLateFourPrime_divides (k M D p : ℕ) (hk : 25≤k)
    (hp : p.Prime) (hp4 : 4≤p) (hpk : p<k) (hwin : k+3≤2*p)
    (hup : 4*(p-1)≤3*(k-1)) (hlo : (k-1)*M<4*D)
    (hbig : D<p*(p-1)-k) (hDisk : strictSmallPrimeDiskInequality k 4 M D) : p∣M := by
  have hd : D<p*p := by
    have hh := Nat.mul_le_mul_left p (show p-1≤p by omega)
    omega
  have hz : 3*D>(p-1)*M := by
    have hx := Nat.mul_le_mul_right M hup
    have hy := Nat.mul_lt_mul_of_pos_left hlo (show 0<3 by decide)
    nlinarith only [hx,hy]
  have hh := hDisk p 1 1 hp (by omega) hpk
    (strictThreeSmallClasses_of_single k p (strictThreeSingleClasses_of_window k p (by omega) (by omega) hwin))
    (strictThreeSmallClasses_of_single 4 p (strictThreeSingleClasses_of_window 4 p (by decide) (by omega) (by omega)))
    (by omega) (by decide) hd (by rw [min_eq_left hp4]; exact hz)
  have hm : M%p=0 := by
    by_contra! h
    have he := Nat.mul_le_mul_left (p*(p-1)-k) (show 1≤M%p by omega)
    simp at he
    omega
  exact Nat.dvd_of_mod_eq_zero hm

/-- Large k prime selection: one Nagura interval suffices.
The earlier-length bound k≤38 is no longer needed. -/
theorem strictLateFourLargePrime (k : ℕ) (hk : 66≤k) (hN : strictNagura) :
    ∃ p : ℕ,p.Prime ∧ 36<p ∧ p<k ∧ k+3≤2*p ∧ 4*(p-1)≤3*(k-1) ∧
      13*k<p*(p-1) := by
  let x := (11*k)/20
  have hx : 25≤x := by dsimp [x]; omega
  obtain ⟨p,hp,hxp,hpu⟩ := hN x hx
  have hxk : 20*x≤11*k ∧ 11*k<20*(x+1) := by dsimp [x]; omega
  have h36 : 36<p := by omega
  have hmul := Nat.mul_le_mul_left p (show 36≤p-1 by omega)
  exact ⟨p,hp,h36,by omega,by omega,by omega,by omega⟩

/-- The scalar small-degree exclusion for ALL k≥25, replacing the
earlier separate k≤38 truncation. Uses only Nagura and the same
unified disk inequality; k<66 uses explicit small prime choices. -/
theorem strictLateFour_allLength_smallPrime_degree (k M D : ℕ) (hk : 25≤k)
    (hM : 0<M) (hlo : (k-1)*M<4*D) (hhi : 3*D<k*M)
    (hN : strictNagura) (hDisk : strictSmallPrimeDiskInequality k 4 M D) : 36<M := by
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
  · obtain ⟨p,hp,hp36,hpk,hwin,hup,hprod⟩ := strictLateFourLargePrime k (by omega) hN
    have hdiv := strictLateFourPrime_divides k M D p hk hp (by omega) hpk hwin hup hlo (by omega) hDisk
    have hle := Nat.le_of_dvd hM hdiv
    omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFourPrime_divides
#print axioms Conjectures.Erdos.P931.strictLateFourLargePrime
#print axioms Conjectures.Erdos.P931.strictLateFour_allLength_smallPrime_degree
