module
public import Erdos931.Geometry.Strict.StrictLongPrimeBands

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder

/-- Exact disk divisibility for arbitrary verified three-small-class
bounds; the two residue multiplicities need not be singletons. -/
theorem strictLongPrime_divides_classes (k l M D p cp cq : ℕ) (hl : 10≤l)
    (hMD : M<D) (hD : D<4*k) (hlo : (k-1)*M<l*D)
    (hp : p.Prime) (hp3 : 3≤p) (hpk : p<k) (hup : 5*(p-1)≤4*(k-1))
    (hprod : 5*k<p*(p-1))
    (hClassesK : strictThreeSmallClasses k p cp) (hClassesL : strictThreeSmallClasses l p cq)
    (hCQ : p*cq<k) (hCP : cp<l)
    (hDisk : strictSmallPrimeDiskInequality k l M D) : p∣M := by
  have hpD : D<p*p := by
    have he := Nat.mul_le_mul_left p (show p-1≤p by omega)
    omega
  have hJ : (p-1)*M<(min l p-1)*D := by
    rcases le_total p l with hpl | hlp
    · rw [min_eq_right hpl]
      exact Nat.mul_lt_mul_of_pos_left hMD (by omega)
    · rw [min_eq_left hlp]
      have ha : (p-1)*l≤(l-1)*(k-1) := by
        have he := Nat.mul_le_mul_right l hup
        have hz := Nat.mul_le_mul_right (k-1) (show 4*l≤5*(l-1) by omega)
        have hh : 5*((p-1)*l)≤5*((l-1)*(k-1)) := by nlinarith only [he,hz]
        omega
      have he := Nat.mul_le_mul_right M ha
      have hf := Nat.mul_lt_mul_of_pos_left hlo (show 0<l-1 by omega)
      have hh : l*((p-1)*M)<l*((l-1)*D) := by nlinarith only [he,hf]
      exact Nat.lt_of_mul_lt_mul_left hh
  have hineq := hDisk p cp cq hp hp3 hpk hClassesK hClassesL hCQ hCP hpD hJ
  have hrem : M%p=0 := by
    by_contra Hz
    have hh := Nat.mul_le_mul_left (p*(p-1)-k) (show 1≤M%p by omega)
    simp at hh
    omega
  exact Nat.dvd_of_mod_eq_zero hrem

/-- Fully scalar late-length≥10 bound from the unified disk premise,
without any Nagura assumption.  Moderate lengths use 17 exact
prime-pair intervals; the tail uses five disjoint Bertrand bands. -/
theorem strictLong_smallPrime_degree_bertrand (k l M D : ℕ) (hk : 25≤k) (hl : 10≤l)
    (hlk : l≤k) (hM : 0<M) (hMD : M<D)
    (hlo : (k-1)*M<l*D) (hhi : (l-1)*D<k*M)
    (hDisk : strictSmallPrimeDiskInequality k l M D) : 4*(l-3)<M := by
  by_contra! hsmall
  have hD : D<4*k := by
    by_contra! h
    have he := Nat.mul_le_mul_left (l-1) h
    have hf := Nat.mul_le_mul_left k hsmall
    have hh : (l-1)*(4*k)≥k*(4*(l-3)) := by
      have hc := Nat.mul_le_mul_left (4*k) (show l-3≤l-1 by omega)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc
    omega
  by_cases hK : k≤12000
  · obtain ⟨p,q,hpq,hp,hq⟩ := strictLongPrime_pair_finite k hk hK
    have hD' := strictSmallPrimeDisk_long k l M D hl hDisk
    have hd := strictLongPrime_divides k l M D p hl hlk hM hMD hsmall hlo hhi hp hD'
    have he := strictLongPrime_divides k l M D q hl hlk hM hMD hsmall hlo hhi hq hD'
    have hc : p.Coprime q := (Nat.coprime_primes hp.1 hq.1).mpr (by omega)
    have hle := Nat.le_of_dvd hM (hc.mul_dvd_of_dvd_of_dvd hd he)
    have hs := hp.2.2.2.2.2
    have hh := Nat.mul_le_mul_left p (show p-1≤q by omega)
    omega
  by_cases hL : l≤48
  · obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (k/3) (by omega)
    have hprod : 5*k<p*(p-1) := by
      have hm := Nat.mul_le_mul_left p (show 16≤p-1 by omega)
      omega
    have hd := strictLongPrime_divides_classes k l M D p 3 1 hl hMD hD hlo hp
      (by omega) (by omega) (by omega) hprod
      (strictThreeSmallClasses_of_box k p 3 (by omega) (by omega) (by omega))
      (strictThreeSmallClasses_of_box l p 1 (by omega) (by omega) (by omega))
      (by omega) (by omega) hDisk
    have hle := Nat.le_of_dvd hM hd
    omega
  · obtain ⟨p,q,hpq,hP,hp48,hpk,hpu,hp250,hpbad,hQ,hq48,hqk,hqu,hq250,hqbad⟩ :=
      strictLongPrime_good_pair k (by omega)
    have hdiv (r : ℕ) (hR : r.Prime) (hr48 : 48*r>k) (hrk : r<k)
        (hru : 5*(r-1)≤4*(k-1)) (hr250 : 250<r)
        (hrbad : ∀ j : Fin 3,¬r∣k+j.val) : r∣M := by
      obtain ⟨hkC,hlC,hC⟩ := strictLongPrimeClasses k l r (by omega) hlk (by omega) hrk hrbad
      have hc : k/r<48 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hprod : 5*k<r*(r-1) := by
        have hm := Nat.mul_le_mul_left r (show 250≤r-1 by omega)
        omega
      exact strictLongPrime_divides_classes k l M D r (k/r) (k/r) hl hMD hD hlo hR
        (by omega) hrk hru hprod hkC hlC hC (by omega) hDisk
    have hd := hdiv p hP hp48 hpk hpu hp250 hpbad
    have he := hdiv q hQ hq48 hqk hqu hq250 hqbad
    have hc := (Nat.coprime_primes hP hQ).mpr hpq
    have hle := Nat.le_of_dvd hM (hc.mul_dvd_of_dvd_of_dvd hd he)
    have hh := (strictLongPrimeBand_product k p q hp48 hq250).1
    omega

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Actual long-late exclusion, using only the unified geometric
disk inequality and no Nagura theorem. -/
theorem strictLongLate_of_disk_bertrand (k l : ℕ) (F G : InfinityPoleMap K)
    (hk : 25≤k) (hl : 10≤l) (hlk : l≤k) (hMD : F.M<G.M)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : False := by
  have hk1 : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by omega
  have hl1 : ((l-1:ℕ):ℤ)=(l:ℤ)-1 := by omega
  have hlow : (k-1)*F.M<l*G.M := by
    rw [← hk1] at hlo
    exact_mod_cast hlo
  have hhigh : (l-1)*G.M<k*F.M := by
    rw [← hl1] at hhi
    exact_mod_cast hhi
  have hlarge := strictLong_smallPrime_degree_bertrand k l F.M G.M hk hl hlk F.M_pos hMD hlow hhigh hDisk
  exact strictCubic_longLate_exclusion k l F G hk hl hlo hhi hp hj hinf hfin hgen hlarge

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLongPrime_divides_classes
#print axioms Conjectures.Erdos.P931.strictLong_smallPrime_degree_bertrand
#print axioms Conjectures.Erdos.P931.strictLongLate_of_disk_bertrand
