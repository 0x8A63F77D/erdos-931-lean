module
public import Erdos931.Foundations.P931FixedCoordinate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-! Extract one actual irreducible factor of the proved arithmetic
exceptional equation supporting infinitely many true integer pairs.
Both coordinate projections are infinite by fixed-coordinate finiteness. -/

public section
noncomputable section
namespace P931.UpstreamRadical

theorem irreducible_infinite_branch (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Irreducible Q ∧
      {x ∈ S | MvPolynomial.aeval (fun i => (x i : ℚ)) Q = 0}.Infinite := by
  classical
  obtain ⟨P,hP,hall⟩ := arithmetic_exceptional_curve k hk
  obtain ⟨f,hf,has⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP
  let T := f.toFinset
  let Z := fun q : MvPolynomial (Fin 2) ℚ =>
    {x ∈ S | MvPolynomial.aeval (fun i => (x i : ℚ)) q = 0}
  have hcover : S ⊆ ⋃ q ∈ (T : Set (MvPolynomial (Fin 2) ℚ)), Z q := by
    intro x hx
    have hP0 := hall x (hgood x hx).1 (hgood x hx).2
    obtain ⟨R,hR⟩ := has.symm.dvd
    have hprod : MvPolynomial.aeval (fun i => (x i : ℚ)) f.prod = 0 := by
      rw [hR,map_mul,hP0,zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    obtain ⟨q,hq,hq0⟩ := Multiset.mem_map.mp hprod
    exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr
      ⟨by simpa [T] using hq, ⟨hx,hq0⟩⟩⟩
  by_contra! H
  have hfin : (⋃ q ∈ (T : Set (MvPolynomial (Fin 2) ℚ)), Z q).Finite :=
    T.finite_toSet.biUnion fun q hq =>
      H q (hf q (by simpa [T] using hq)).irreducible
  exact hS (hfin.subset hcover)

theorem true_pairs_infinite_projection (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) (i : Fin 2) :
    ((fun x : Fin 2 → ℤ => x i) '' S).Infinite := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> simp [j]
  intro hfin
  apply hS
  apply Set.Finite.of_finite_fibers (fun x : Fin 2 → ℤ => x i) hfin
  intro a _
  apply (finite_fixed_coordinate k (fun l => (by norm_num : 2 ≤ 3).trans (hk l))
    i j hij a).subset
  exact fun x hx => ⟨(hgood x hx.1).1,(hgood x hx.1).2,hx.2⟩

/-- The exact arithmetic handoff before normalization: one irreducible
curve, an infinite set of actual integer points, and neither coordinate
projection is finite. -/
theorem irreducible_branch_with_infinite_projections (k : Fin 2 → ℕ)
    (hk : ∀ i, 3 ≤ k i) (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Irreducible Q ∧
      ∃ T : Set (Fin 2 → ℤ), T ⊆ S ∧ T.Infinite ∧
        (∀ x ∈ T, MvPolynomial.aeval (fun i => (x i : ℚ)) Q = 0) ∧
        (∀ i, ((fun x : Fin 2 → ℤ => x i) '' T).Infinite) := by
  obtain ⟨Q,hQ,hT⟩ := irreducible_infinite_branch k hk S hS hgood
  refine ⟨Q,hQ,{x ∈ S | MvPolynomial.aeval (fun i => (x i : ℚ)) Q = 0},
    fun x hx => hx.1,hT,fun x hx => hx.2,?_⟩
  exact fun i => true_pairs_infinite_projection k hk _ hT (fun x hx => hgood x hx.1) i

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.irreducible_infinite_branch
#print axioms P931.UpstreamRadical.true_pairs_infinite_projection
#print axioms P931.UpstreamRadical.irreducible_branch_with_infinite_projections
