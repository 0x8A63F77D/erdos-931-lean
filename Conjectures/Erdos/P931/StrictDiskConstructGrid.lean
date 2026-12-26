module
public import Conjectures.Erdos.P931.StrictDiskGridSequence

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- The complete exact finite level sequence constructed from all
nonzero anchor distances and both maps' strict unit crossings. -/
structure StrictDiskActualGrid (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) : Prop where
  strict : ∀ i<n,ρ i<ρ (i+1)
  nz : ∀ i≤n,ρ i≠0
  gap : ∀ i<n,∀ x∈A,∀ y∈A,strictDiskDist O x y≤ρ i ∨ ρ (i+1)≤strictDiskDist O x y
  earlyCross : ∀ i<n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) P Q<1 ∧
    1<strictDiskGaussRat O x (ρ (i+1)) P Q ∨
    strictDiskGaussRat O x (ρ (i+1)) P Q<1 ∧ 1<strictDiskGaussRat O x (ρ i) P Q)
  lateCross : ∀ i<n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) U V<1 ∧
    1<strictDiskGaussRat O x (ρ (i+1)) U V ∨
    strictDiskGaussRat O x (ρ (i+1)) U V<1 ∧ 1<strictDiskGaussRat O x (ρ i) U V)
  covers : ∀ t,ρ 0≤t→t≤ρ n→(∃ i≤n,t=ρ i) ∨ ∃ i<n,ρ i<t ∧ t<ρ (i+1)

/-- A finite grid with prescribed lower and upper positive cut radii
exists for any two actual split rational functions whose roots and
poles are among the anchors. All its adjacent edges are threshold
subdivided and root-free. -/
theorem strictDisk_construct_grid (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (hDist : ∀ x∈A,∀ y∈A,strictDiskDist O x y=0 ∨
      r≤strictDiskDist O x y ∧ strictDiskDist O x y≤s)
    (P Q U V : K[X]) (hP : P≠0) (hQ : Q≠0) (hU : U≠0) (hV : V≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (hu : ∀ a∈U.roots,a∈A) (hv : ∀ a∈V.roots,a∈A) :
    ∃ ρ : ℕ→O.ValueGroup,∃ n : ℕ,0<n ∧ ρ 0=r ∧ ρ n=s ∧
      StrictDiskActualGrid O A ρ n P Q U V := by
  classical
  let R := insert r (insert s (((A.product A).image (fun xy=>strictDiskDist O xy.1 xy.2)).erase 0))
  let F : Finset (K[X]×K[X]) := {(P,Q),(U,V)}
  let T := strictDiskRefinedGrid O A F R
  have hrR : r∈R := Finset.mem_insert_self _ _
  have hsR : s∈R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hRrange : ∀ t∈R,r≤t ∧ t≤s := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨le_rfl,hrs.le⟩
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨hrs.le,le_rfl⟩
    obtain ⟨h0,ht⟩:=Finset.mem_erase.mp ht
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
    exact (hDist a ha b hb).resolve_left h0
  have hRnz : ∀ t∈R,t≠0 := fun t ht=>
    ((pos_iff_ne_zero.mpr hr).trans_le (hRrange t ht).1).ne'
  have hDr : ∀ x∈A,∀ y∈A,strictDiskDist O x y=0 ∨ strictDiskDist O x y∈R := by
    intro x hx y hy
    by_cases h : strictDiskDist O x y=0
    · exact Or.inl h
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨h,Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩)))
  have hRT : R⊆T := strictDisk_refined_base_subset O A F R
  have hTnz : ∀ t∈T,t≠0 := by
    intro t ht
    obtain ⟨⟨a,ha,hat⟩,_⟩:=strictDisk_refined_bracket O A F R t ht
    exact ((pos_iff_ne_zero.mpr (hRnz a ha)).trans_le hat).ne'
  have hTrange : ∀ t∈T,r≤t ∧ t≤s := by
    intro t ht
    obtain ⟨⟨a,ha,hat⟩,⟨b,hb,htb⟩⟩:=strictDisk_refined_bracket O A F R t ht
    exact ⟨(hRrange a ha).1.trans hat,htb.trans (hRrange b hb).2⟩
  have hTcard : 0<T.card := Finset.card_pos.mpr ⟨r,hRT hrR⟩
  let n := T.card-1
  let ρ := strictDiskGridRadius O T
  have hi (i : ℕ) (h : i≤n) : i<T.card := by dsimp [n] at h;omega
  have hm (i : ℕ) (h : i≤n) : ρ i∈T := strictDisk_grid_radius_mem O T i (hi i h)
  have hstrict (i j : ℕ) (hij : i<j) (hj : j≤n) : ρ i<ρ j :=
    strictDisk_grid_radius_strict O T i j hij (hi j hj)
  have hρ0 : ρ 0=r := by
    obtain ⟨i,hit,hir⟩:=strictDisk_grid_radius_surjective O T r (hRT hrR)
    change ρ i=r at hir
    have hin : i≤n := by dsimp [n];omega
    by_cases h : i=0
    · simpa only [h] using hir
    · have hx := hstrict 0 i (Nat.pos_of_ne_zero h) hin
      exact False.elim (hx.not_ge (hir.symm ▸ (hTrange _ (hm 0 (Nat.zero_le _))).1))
  have hρn : ρ n=s := by
    obtain ⟨i,hit,his⟩:=strictDisk_grid_radius_surjective O T s (hRT hsR)
    change ρ i=s at his
    have hin : i≤n := by dsimp [n];omega
    rcases lt_or_eq_of_le hin with h|h
    · have hx := hstrict i n h le_rfl
      exact False.elim (hx.not_ge (his.symm ▸ (hTrange _ (hm n le_rfl)).2))
    · simpa only [h] using his
  have hn : 0<n := by
    by_contra! hn
    have hn' : n=0 := by omega
    rw [hn',hρ0] at hρn
    exact hrs.ne hρn
  refine ⟨ρ,n,hn,hρ0,hρn,?_⟩
  constructor
  · intro i hi
    exact hstrict i (i+1) (Nat.lt_succ_self _) hi
  · exact fun i hi=>hTnz _ (hm i hi)
  · intro i hin
    exact strictDisk_grid_anchor_gap O A T (fun x hx y hy=>(hDr x hx y hy).imp_right (fun h=>hRT h))
      i (hi (i+1) hin)
  · intro i hin x hx
    exact strictDisk_refined_no_crossing O A F R hRnz hDr x hx P Q (by simp [F])
      hP hQ hp hq _ _ (hm i hin.le) (hm (i+1) hin) (hstrict i (i+1) (Nat.lt_succ_self _) hin)
      (strictDisk_grid_radius_gap O T i (hi (i+1) hin))
  · intro i hin x hx
    exact strictDisk_refined_no_crossing O A F R hRnz hDr x hx U V (by simp [F])
      hU hV hu hv _ _ (hm i hin.le) (hm (i+1) hin) (hstrict i (i+1) (Nat.lt_succ_self _) hin)
      (strictDisk_grid_radius_gap O T i (hi (i+1) hin))
  · intro t h₁ h₂
    by_cases ht : ∃ i≤n,t=ρ i
    · exact Or.inl ht
    · right
      let S := (Finset.range (n+1)).filter (fun i=>ρ i<t)
      have hS : S.Nonempty := by
        refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),?_⟩⟩
        exact lt_of_le_of_ne h₁ (fun h=>ht ⟨0,Nat.zero_le _,h.symm⟩)
      obtain ⟨i,hiS,hmax⟩:=Finset.exists_max_image S id hS
      obtain ⟨hir,hit⟩:=Finset.mem_filter.mp hiS
      have hin : i≤n := by have hh := Finset.mem_range.mp hir;omega
      have hin' : i<n := by
        apply lt_of_le_of_ne hin
        intro he
        rw [he] at hit
        exact hit.not_ge h₂
      refine ⟨i,hin',hit,?_⟩
      by_contra! h
      have hlt : ρ (i+1)<t := lt_of_le_of_ne h (fun he=>ht ⟨i+1,hin',he.symm⟩)
      have hiS' : i+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt⟩
      have hh := hmax (i+1) hiS'
      dsimp at hh
      omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_construct_grid
