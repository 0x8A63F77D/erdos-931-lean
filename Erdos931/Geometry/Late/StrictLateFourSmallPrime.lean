module
public import Erdos931.Geometry.Interior.StrictInteriorPrimeScalar
public import Erdos931.Geometry.Late.StrictLateFourUpperComplete

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section

/-- Three nonempty residue classes of size at most c_p, an exact
sufficient form of the third-smallest-class bound in the disk lemma. -/
def strictThreeSmallClasses (L p c : ℕ) : Prop :=
  ∃ r : Fin 3→ℕ,Function.Injective r ∧ ∀ i,r i<p ∧
    0<((Finset.range L).filter (fun a=>a%p=r i)).card ∧
    ((Finset.range L).filter (fun a=>a%p=r i)).card≤c

theorem strictThreeSmallClasses_of_box (L p c : ℕ) (hL : 3≤L) (hp : 3≤p)
    (hbox : L≤c*p) : strictThreeSmallClasses L p c := by
  refine ⟨Fin.val,Fin.val_injective,?_⟩
  intro i
  have hi := i.isLt
  have hip : i.val<p := by omega
  have hil : i.val<L := by omega
  let S := (Finset.range L).filter (fun a=>a%p=i.val)
  have hm : i.val∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil,Nat.mod_eq_of_lt hip⟩
  refine ⟨hip,Finset.card_pos.mpr ⟨i.val,hm⟩,?_⟩
  have hh : S.card≤(Finset.range c).card := by
    refine Finset.card_le_card_of_injOn (fun a=>a/p) ?_ ?_
    · intro a ha
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr (haL.trans_le hbox))
    · intro a ha b hb he
      have ham := (Finset.mem_filter.mp ha).2
      have hbm := (Finset.mem_filter.mp hb).2
      have h1 := Nat.mod_add_div a p
      have h2 := Nat.mod_add_div b p
      change a/p=b/p at he
      rw [ham,he] at h1
      rw [hbm] at h2
      omega
  simpa using hh

theorem strictThreeSmallClasses_of_single (L p : ℕ) (h : strictThreeSingleClasses L p) :
    strictThreeSmallClasses L p 1 := by
  obtain ⟨r,hr,hc⟩ := h
  refine ⟨r,hr,?_⟩
  intro i
  obtain ⟨hp,hL,huniq⟩ := hc i
  have he : (Finset.range L).filter (fun a=>a%p=r i)={r i} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    exact ⟨fun h=>huniq a h.1 h.2,fun h=>by rw [h]; exact ⟨hL,Nat.mod_eq_of_lt hp⟩⟩
  exact ⟨hp,by rw [he,Finset.card_singleton]; decide,by rw [he,Finset.card_singleton]⟩

/-- Unified still-unported nonarchimedean disk inequality from the
paper. Explicit class-size bounds replace any implicit sorted list.
Both the long-late and late-four scalar consumers follow from it. -/
def strictSmallPrimeDiskInequality (k l M D : ℕ) : Prop :=
  ∀ p cp cq : ℕ,p.Prime→3≤p→p<k→strictThreeSmallClasses k p cp→
    strictThreeSmallClasses l p cq→p*cq<k→cp<l→D<p*p→
    (min l p-1)*D>(p-1)*M→(p*(p-1)-k)*(M%p)≤D

theorem strictSmallPrimeDisk_long (k l M D : ℕ) (hl : 10≤l)
    (h : strictSmallPrimeDiskInequality k l M D) : strictLongDiskInequality k l M D := by
  intro p hp hp3 hpk hk1 hl1 hd hs
  exact h p 1 1 hp hp3 hpk (strictThreeSmallClasses_of_single k p hk1)
    (strictThreeSmallClasses_of_single l p hl1) (by omega) (by omega) hd hs

/-- The three explicit late-four primes meet the actual class bounds
of the disk lemma (early classes of size≤3, late singleton classes). -/
theorem strictLateFourDisk_specialize (k M D : ℕ) (hk : 25≤k) (hk' : k≤38)
    (h : strictSmallPrimeDiskInequality k 4 M D)
    (p : ℕ) (hp : p=17∨p=19∨p=23) (hD : D<p*p)
    (hz : 3*D>(p-1)*M) : (p*(p-1)-k)*(M%p)≤D := by
  rcases hp with rfl|rfl|rfl <;>
    apply h _ 3 1 (by decide) (by decide) (by omega)
      (strictThreeSmallClasses_of_box k _ 3 (by omega) (by omega) (by omega))
      (strictThreeSmallClasses_of_box 4 _ 1 (by decide) (by omega) (by omega))
      (by omega) (by decide) hD <;> exact hz

/-- Exact small-degree exclusion for late four: the only geometric
input is the unified small-prime disk inequality. No Nagura input,
no finite matrix certificates. -/
theorem strictLateFour_smallPrime_degree (k M D : ℕ) (hk : 25≤k) (hk' : k≤38)
    (hM : 0<M) (hlo : (k-1)*M<4*D) (hhi : 3*D<k*M)
    (h : strictSmallPrimeDiskInequality k 4 M D) : 36<M := by
  by_contra! hm
  have hD456 : D<456 := by
    have hh := Nat.mul_le_mul hk' hm
    omega
  have hz : 6*M<D := by
    have hh := Nat.mul_le_mul_right M (show 24≤k-1 by omega)
    omega
  by_cases hD : 361≤D
  · have hm' : 28<M := by
      by_contra! hM'
      have hh := Nat.mul_le_mul hk' hM'
      omega
    have hrem : 6≤M%23 := by omega
    have hr := strictLateFourDisk_specialize k M D hk hk' h 23 (Or.inr (Or.inr rfl))
      (by omega) (by omega)
    have hh := Nat.mul_le_mul_left (23*(23-1)-k) hrem
    omega
  · have hr := strictLateFourDisk_specialize k M D hk hk' h 19 (Or.inr (Or.inl rfl))
      (by omega) (by omega)
    have hrem : M%19≤1 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (19*(19-1)-k) h
      omega
    have hc : M=1∨M=19∨M=20 := by omega
    rcases hc with rfl|rfl|rfl
    · simp at hhi hr
      omega
    · have h17 := strictLateFourDisk_specialize k 19 D hk hk' h 17 (Or.inl rfl) (by omega) (by omega)
      norm_num at h17
      omega
    · have h17 := strictLateFourDisk_specialize k 20 D hk hk' h 17 (Or.inl rfl) (by omega) (by omega)
      norm_num at h17
      omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictThreeSmallClasses_of_box
#print axioms Conjectures.Erdos.P931.strictThreeSmallClasses_of_single
#print axioms Conjectures.Erdos.P931.strictSmallPrimeDisk_long
#print axioms Conjectures.Erdos.P931.strictLateFourDisk_specialize
#print axioms Conjectures.Erdos.P931.strictLateFour_smallPrime_degree
