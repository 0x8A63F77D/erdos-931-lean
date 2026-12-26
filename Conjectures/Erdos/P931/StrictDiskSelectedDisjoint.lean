module
public import Conjectures.Erdos.P931.StrictDiskSelectedBoundaries
public import Conjectures.Erdos.P931.StrictDiskDirectionDisjoint
public import Conjectures.Erdos.P931.StrictDiskConstructGrid

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem strictDisk_grid_strict_order (O : ValuationSubring K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (h : ∀ i<n,ρ i<ρ (i+1))
    (i j : ℕ) (hij : i < j) (hj : j≤n) : ρ i<ρ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact h j hj
    · have hlt : i < j := by omega
      exact (ih hlt (by omega)).trans (h j hj)

private theorem strictDisk_selected_unit_poly (O : ValuationSubring K) (A C : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p : ℕ) (P Q : K[X]) (hQ : Q≠0)
    (hnz : ∀ i≤n,ρ i≠0)
    (i : ℕ) (h : (i,C)∈strictDiskSelected O A ρ n p P Q)
    (x : K) (hx : x∈C) :
    strictDiskGaussPoly O x (ρ (i+1)) P=strictDiskGaussPoly O x (ρ (i+1)) Q := by
  obtain ⟨hi,hC,hunit,_,_⟩:=strictDisk_selected_facts O A ρ n p P Q i C h
  rw [strictDisk_levelValue_center O A C (ρ (i+1)) hC x hx P Q] at hunit
  unfold strictDiskGaussRat at hunit
  exact (div_eq_one_iff_eq (strictDisk_gaussPoly_ne_zero O x _ (hnz (i+1) (by omega)) Q hQ)).mp hunit

/-- An eligible pole-free child of a larger selected unit boundary
is disjoint from every child of a smaller selected boundary. The
argument uses actual bounded pole-free disk geometry, not a
hypothesized disjointness of charge sets. -/
theorem strictDisk_selected_children_ordered (O : ValuationSubring K) (A C D B E : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p i j : ℕ) (P Q U V : K[X])
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (hP : P≠0) (hQ : Q≠0) (hq : ∀ a∈Q.roots,a∈A)
    (hC : (i,C)∈strictDiskSelected O A ρ n p P Q)
    (hD : (j,D)∈strictDiskSelected O A ρ n p P Q)
    (hB : B∈strictDiskLevelChildren O A C (ρ i))
    (hE : E∈strictDiskLevelChildren O A D (ρ j))
    (hnoPole : strictDiskAnchorCount Q.roots B=0)
    (hij : j < i) :
    Disjoint B E := by
  obtain ⟨hi,hC',hCunit,hCpos,_⟩:=strictDisk_selected_facts O A ρ n p P Q i C hC
  obtain ⟨hj,hD',hDunit,hDpos,_⟩:=strictDisk_selected_facts O A ρ n p P Q j D hD
  obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A C (ρ (i+1)) hC'
  obtain ⟨y,hy⟩:=strictDisk_level_nonempty O A D (ρ (j+1)) hD'
  obtain ⟨τ,hτ⟩:=O.valuation_surjective (ρ (i+1))
  have huC := strictDisk_selected_unit_poly O A C ρ n p P Q hQ G.nz i hC x hx
  have huD := strictDisk_selected_unit_poly O A D ρ n p P Q hQ G.nz j hD y hy
  have hpos : 0<(strictDiskClusterSlope P Q D).toNat+
    ∑ E∈strictDiskLevelChildren O A D (ρ j),(-strictDiskClusterSlope P Q E).toNat := by
    unfold strictDiskVertexDegree strictDiskBoundaryDegreeAt at hDpos
    simp only [hDunit,ite_true] at hDpos
    exact hDpos
  apply strictDisk_distinct_boundary_children O A C D B E P Q hP hq x y τ (ρ i) (ρ j) (ρ (j+1))
    _ (G.nz (j+1) (by omega)) _ (G.strict j (by omega)) _ hx hD' hy hB hE _ hnoPole _ huD hpos
  · rw [hτ]
    exact strictDisk_grid_strict_order O ρ n G.strict (j+1) (i+1) (by omega) (by omega)
  · rw [hτ];exact G.strict i (by omega)
  · rwa [hτ]
  · rw [hτ];exact G.gap i (by omega)
  · rwa [hτ]

/-- Eligible pole-free children of distinct selected vertices are
pairwise disjoint, including the same-radius case. -/
theorem strictDisk_selected_children_disjoint (O : ValuationSubring K) (A C D B E : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p i j : ℕ) (P Q U V : K[X])
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (hP : P≠0) (hQ : Q≠0) (hq : ∀ a∈Q.roots,a∈A)
    (hC : (i,C)∈strictDiskSelected O A ρ n p P Q)
    (hD : (j,D)∈strictDiskSelected O A ρ n p P Q)
    (hB : B∈strictDiskLevelChildren O A C (ρ i))
    (hE : E∈strictDiskLevelChildren O A D (ρ j))
    (hnoB : strictDiskAnchorCount Q.roots B=0)
    (hnoE : strictDiskAnchorCount Q.roots E=0)
    (hne : (i,C)≠(j,D)) :
    Disjoint B E := by
  classical
  rcases lt_trichotomy i j with h|h|h
  · exact (strictDisk_selected_children_ordered O A D C E B ρ n p j i P Q U V
      G hP hQ hq hD hC hE hB hnoE h).symm
  · subst j
    have hCD : C≠D := fun h=>hne (congrArg (Prod.mk i) h)
    have hCl := (strictDisk_selected_facts O A ρ n p P Q i C hC).2.1
    have hDl := (strictDisk_selected_facts O A ρ n p P Q i D hD).2.1
    have hd := strictDisk_level_disjoint O A C D (ρ (i+1)) hCl hDl hCD
    exact Finset.disjoint_left.mpr (fun a ha hb=>Finset.disjoint_left.mp hd
      ((Finset.mem_filter.mp hB).2 ha) ((Finset.mem_filter.mp hE).2 hb))
  · exact strictDisk_selected_children_ordered O A C D B E ρ n p i j P Q U V
      G hP hQ hq hC hD hB hE hnoB h

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_grid_strict_order
#print axioms Conjectures.Erdos.P931.strictDisk_selected_children_ordered
#print axioms Conjectures.Erdos.P931.strictDisk_selected_children_disjoint
