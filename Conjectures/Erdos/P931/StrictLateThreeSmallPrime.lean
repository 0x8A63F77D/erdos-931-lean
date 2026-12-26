module
public import Conjectures.Erdos.P931.StrictLateFourBertrand

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931

/-- If k+3≤3p, the last three residue classes under p have at
most two labels; each has at least one because p<k. -/
theorem strictThreeSmallClasses_two (k p : ℕ) (hp : 3≤p) (hpk : p<k)
    (h : k+3≤3*p) : strictThreeSmallClasses k p 2 := by
  let r : Fin 3→ℕ := fun i=>p-3+i.val
  refine ⟨r,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    dsimp [r] at hij
    omega
  · intro i
    have hi : r i<p := by dsimp [r]; omega
    have him : r i<k := hi.trans hpk
    let S := (Finset.range k).filter fun a=>a%p=r i
    have hm : r i∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him,Nat.mod_eq_of_lt hi⟩
    refine ⟨hi,Finset.card_pos.mpr ⟨_,hm⟩,?_⟩
    have hbound : S.card≤(Finset.range 2).card := by
      apply Finset.card_le_card_of_injOn (fun a=>a/p)
      · intro a ha
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ham := (Finset.mem_filter.mp ha).2
        have he := Nat.mod_add_div a p
        rw [ham] at he
        apply Finset.mem_range.mpr
        by_contra! hn
        have hm := Nat.mul_le_mul_left p hn
        dsimp [r] at he
        omega
      · intro a ha b hb he
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have haeq := Nat.mod_add_div a p
        have hbeq := Nat.mod_add_div b p
        change a/p=b/p at he
        rw [ha',he] at haeq
        rw [hb'] at hbeq
        omega
    simpa using hbound

/-- Three elementary fixed-prime intervals plus Bertrand suffice;
no enumeration of the 468 length-degree pairs is required. -/
theorem strictLateThreePrime (k : ℕ) (hk : 25≤k) :
    ∃ p : ℕ,p.Prime ∧ 12<p ∧ p<k ∧ k+3≤3*p ∧
      3*(p-1)≤2*(k-1) ∧ 6*k<p*p ∧ k+k/2<p*(p-1) := by
  by_cases h28 : k≤28
  · exact ⟨13,by decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases h48 : k≤48
  · exact ⟨17,by decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases h63 : k≤63
  · exact ⟨23,by decide,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · let n := (k+2)/3
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by dsimp [n]; omega)
    have hpodd := hp.odd_of_ne_two (by dsimp [n] at hlo; omega)
    have hp2 : p<2*n := by obtain ⟨r,hr⟩ := hpodd; omega
    have hp23 : 23≤p := by dsimp [n] at hlo; omega
    have h3 : k+3≤3*p := by dsimp [n] at hlo; omega
    have hsq : 6*k<p*p := by
      have he := Nat.mul_le_mul_right p h3
      have hf := Nat.mul_le_mul_left k (show 18≤p by omega)
      nlinarith only [he,hf,hp23,h3]
    have hprod : k+k/2<p*(p-1) := by
      have he := Nat.mul_le_mul_left p (show 5≤p-1 by omega)
      omega
    exact ⟨p,hp,by omega,by dsimp [n] at hp2; omega,h3,by dsimp [n] at hp2; omega,hsq,hprod⟩

/-- Once multiplicative descent gives M≤12, the genuine
small-prime inequality alone excludes all k≥25 with l=3. -/
theorem strictLateThree_smallPrime_excludes (k M D : ℕ) (hk : 25≤k)
    (hM : 0<M) (hm : M≤12) (hlo : (k-1)*M<3*D) (hhi : 2*D<k*M)
    (hDisk : strictSmallPrimeDiskInequality k 3 M D) : False := by
  obtain ⟨p,hp,hp12,hpk,hclass,hz,hD,hprod⟩ := strictLateThreePrime k hk
  have hDb : D<6*k := by have he := Nat.mul_le_mul_left k hm; omega
  have hratio : (p-1)*M<2*D := by
    have he := Nat.mul_le_mul_right M hz
    have hf := Nat.mul_lt_mul_of_pos_left hlo (by decide : 0<2)
    nlinarith only [he,hf]
  have he := hDisk p 2 1 hp (by omega) hpk
    (strictThreeSmallClasses_two k p (by omega) hpk hclass)
    (strictThreeSmallClasses_of_box 3 p 1 (by decide) (by omega) (by omega))
    (by omega) (by decide) (by omega) (by rw [min_eq_left (by omega : 3≤p)]; exact hratio)
  rw [Nat.mod_eq_of_lt (by omega : M<p)] at he
  have h1 : k≤2*(p*(p-1)-k) := by omega
  have h2 := Nat.mul_le_mul_right M h1
  rw [Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_left 2 he
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictThreeSmallClasses_two
#print axioms Conjectures.Erdos.P931.strictLateThreePrime
#print axioms Conjectures.Erdos.P931.strictLateThree_smallPrime_excludes
