module
public import Conjectures.Erdos.P931.StrictDiskRefinedGrid
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- Ascending enumeration of all distinct exact radii, with an
irrelevant zero fallback outside the finite index range. -/
def strictDiskGridRadius (O : ValuationSubring K) (R : Finset O.ValueGroup)
    (i : ℕ) : O.ValueGroup :=
  if h : i<R.card then R.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem strictDisk_grid_radius_mem (O : ValuationSubring K) (R : Finset O.ValueGroup)
    (i : ℕ) (hi : i<R.card) : strictDiskGridRadius O R i∈R := by
  unfold strictDiskGridRadius
  rw [dite_eq_left hi]
  exact R.orderEmbOfFin_mem rfl _

theorem strictDisk_grid_radius_strict (O : ValuationSubring K) (R : Finset O.ValueGroup)
    (i j : ℕ) (hij : i<j) (hj : j<R.card) :
    strictDiskGridRadius O R i<strictDiskGridRadius O R j := by
  unfold strictDiskGridRadius
  rw [dite_eq_left (hij.trans hj),dite_eq_left hj]
  exact (R.orderEmbOfFin rfl).strictMono (show (⟨i,hij.trans hj⟩:Fin R.card)<⟨j,hj⟩ from hij)

theorem strictDisk_grid_radius_surjective (O : ValuationSubring K)
    (R : Finset O.ValueGroup) (r : O.ValueGroup) (hr : r∈R) :
    ∃ i<R.card,strictDiskGridRadius O R i=r := by
  have he : r∈Set.range (R.orderEmbOfFin rfl) := by
    rw [R.range_orderEmbOfFin rfl]
    exact hr
  obtain ⟨i,hi⟩:=he
  refine ⟨i,i.isLt,?_⟩
  unfold strictDiskGridRadius
  rwa [dite_eq_left i.isLt]

theorem strictDisk_grid_radius_gap (O : ValuationSubring K) (R : Finset O.ValueGroup)
    (i : ℕ) (hi : i+1<R.card) :
    ∀ r∈R,¬(strictDiskGridRadius O R i<r ∧ r<strictDiskGridRadius O R (i+1)) := by
  intro r hr hh
  obtain ⟨j,hj,hjr⟩:=strictDisk_grid_radius_surjective O R r hr
  have h₁ : i<j := by
    by_contra! h
    rcases lt_or_eq_of_le h with h|h
    · have ht := strictDisk_grid_radius_strict O R j i h (Nat.lt_trans (Nat.lt_succ_self i) hi)
      exact hh.1.not_ge (hjr ▸ ht.le)
    · subst j
      exact hh.1.ne hjr
  have h₂ : j < i + 1 := by
    by_contra! h
    rcases lt_or_eq_of_le h with h|h
    · have ht := strictDisk_grid_radius_strict O R (i+1) j h hj
      exact hh.2.not_ge (hjr ▸ ht.le)
    · subst j
      exact hh.2.ne hjr.symm
  omega

/-- If all nonzero actual pair distances are in the grid, every
successive radial edge contains no intermediate anchor distance. -/
theorem strictDisk_grid_anchor_gap (O : ValuationSubring K) (A : Finset K)
    (R : Finset O.ValueGroup) (hDist : ∀ x∈A,∀ y∈A,
      strictDiskDist O x y=0 ∨ strictDiskDist O x y∈R)
    (i : ℕ) (hi : i+1<R.card) :
    ∀ x∈A,∀ y∈A,strictDiskDist O x y≤strictDiskGridRadius O R i ∨
      strictDiskGridRadius O R (i+1)≤strictDiskDist O x y := by
  intro x hx y hy
  rcases hDist x hx y hy with h|h
  · rw [h];exact Or.inl zero_le
  · by_contra! hg
    exact strictDisk_grid_radius_gap O R i hi _ h hg

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_grid_radius_mem
#print axioms Conjectures.Erdos.P931.strictDisk_grid_radius_strict
#print axioms Conjectures.Erdos.P931.strictDisk_grid_radius_surjective
#print axioms Conjectures.Erdos.P931.strictDisk_grid_radius_gap
#print axioms Conjectures.Erdos.P931.strictDisk_grid_anchor_gap
