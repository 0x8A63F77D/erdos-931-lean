module
public import Erdos931.Geometry.Strict.StrictLongPrimeFinite

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931

/-- The three final residue classes have size at most floor(k/p)
provided none of k,k+1,k+2 is divisible by p.  The same three
classes work for every late length l≥p; smaller lengths use any
three singleton classes. -/
theorem strictLongPrimeClasses (k l p : ℕ) (hl : 3≤l) (hlk : l≤k)
    (hp : 3≤p) (hpk : p<k) (hbad : ∀ j : Fin 3,¬p∣k+j.val) :
    strictThreeSmallClasses k p (k/p) ∧
    strictThreeSmallClasses l p (k/p) ∧ p*(k/p)<k := by
  have hr0 : k%p≠0 := by
    intro h
    exact hbad 0 (by simpa using Nat.dvd_of_mod_eq_zero h)
  have hr : k%p≤p-3 := by
    by_contra! h
    have hm := Nat.mod_lt k (show 0<p by omega)
    have hh := Nat.mod_add_div k p
    rcases (show k%p=p-1∨k%p=p-2 by omega) with he|he
    · apply hbad 1
      refine ⟨k/p+1,?_⟩
      change k+1=p*(k/p+1)
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · apply hbad 2
      refine ⟨k/p+1,?_⟩
      change k+2=p*(k/p+1)
      rw [Nat.mul_add,Nat.mul_one]
      omega
  have hpos : 0<k/p := Nat.div_pos (by omega) (by omega)
  have hbox : p*(k/p)<k := by
    have hh := Nat.mod_add_div k p
    omega
  have hclasses (L : ℕ) (hL : 3≤L) (hLp : p≤L) (hLk : L≤k) :
      strictThreeSmallClasses L p (k/p) := by
    let r : Fin 3→ℕ := fun i=>p-3+i.val
    refine ⟨r,?_,?_⟩
    · intro a b hab
      apply Fin.ext
      unfold r at hab
      omega
    · intro i
      have hi := i.isLt
      have hir : r i<p := by dsimp [r]; omega
      have hirl : r i<L := by omega
      let S := (Finset.range L).filter (fun a=>a%p=r i)
      have hm : r i∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hirl,Nat.mod_eq_of_lt hir⟩
      refine ⟨hir,Finset.card_pos.mpr ⟨r i,hm⟩,?_⟩
      have hh : S.card≤(Finset.range (k/p)).card := by
        refine Finset.card_le_card_of_injOn (fun a=>a/p) ?_ ?_
        · intro a ha
          have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have ham := (Finset.mem_filter.mp ha).2
          have haeq := Nat.mod_add_div a p
          rw [ham] at haeq
          apply Finset.mem_range.mpr
          by_contra! hn
          have hh := Nat.mul_le_mul_left p hn
          have hk := Nat.mod_add_div k p
          have hr' : k%p≤r i := by dsimp [r]; omega
          omega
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
  refine ⟨hclasses k (by omega) (by omega) le_rfl,?_,hbox⟩
  by_cases hpl : p≤l
  · exact hclasses l hl hpl hlk
  · apply strictThreeSmallClasses_of_box l p (k/p) hl hp
    have hh := Nat.mul_le_mul_right p (show 1≤k/p by omega)
    omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLongPrimeClasses
