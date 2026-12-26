module
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantMultiplicity

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Distinct parameter values consume disjoint parts of the global
degree, even if the polynomial has additional uncounted roots. -/
theorem finite_rootMultiplicity_sum_le_degree (p : K[X]) (s : Finset K) :
    ∑ y∈s,rootMultiplicity y p ≤ p.natDegree := by
  simp only [← count_roots]
  calc
    ∑ y∈s,p.roots.count y ≤ ∑ y∈s∪p.roots.toFinset,p.roots.count y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>Nat.zero_le _)
    _ = p.roots.card := Multiset.sum_count_eq_card (fun a ha=>Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ p.natDegree := card_roots' _

/-- Simultaneous collision budget: simple marked fibres and an arbitrary
disjoint set of unmarked charges share the very same global polynomial.
The unmarked charges still have to be justified by genuine local orders. -/
theorem marked_and_unmarked_collision_budget [CharZero K] [IsAlgClosed K]
    (f g : K[X]) (s t : Finset K) (r : K→ℕ)
    (hg : 0<g.natDegree) (hne : fibreCollisionResultant f g≠0)
    (hs : ∀ y∈s,∀ a∈(g-C y).roots,rootMultiplicity a (g-C y)=1)
    (ht : ∀ y∈t,r y≤rootMultiplicity y (fibreCollisionResultant f g))
    (hst : Disjoint s t) :
    (∑ y∈s,branchCollisionWeight f (g-C y).roots.toFinset) +
      (∑ y∈t,r y) ≤ (fibreCollisionResultant f g).natDegree := by
  have h1 := Finset.sum_le_sum (s:=s) (fun y hy=>simple_fibre_collision_multiplicity f g y hg hne (hs y hy))
  have h2 := Finset.sum_le_sum (s:=t) ht
  have h3 := add_le_add h1 h2
  rw [← Finset.sum_union hst] at h3
  exact h3.trans (finite_rootMultiplicity_sum_le_degree _ _)

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.finite_rootMultiplicity_sum_le_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.marked_and_unmarked_collision_budget
