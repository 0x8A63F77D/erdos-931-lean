module
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantBudget

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The ramification value polynomial counts all finite critical points with
their derivative multiplicities. Coincident critical values are retained. -/
@[expose] def ramificationValuePolynomial (g : K[X]) : K[X] :=
  ((g.derivative.roots.map (fun a => g.eval a)).map (fun y => X-C y)).prod

theorem ramificationValuePolynomial_monic (g : K[X]) :
    (ramificationValuePolynomial g).Monic := by
  unfold ramificationValuePolynomial
  exact monic_multisetProd_X_sub_C _

theorem ramificationValuePolynomial_degree [IsAlgClosed K] [CharZero K] (g : K[X]) :
    (ramificationValuePolynomial g).natDegree = g.natDegree-1 := by
  unfold ramificationValuePolynomial
  rw [natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map,
    IsAlgClosed.card_roots_eq_natDegree,natDegree_derivative]

/-- The root multiplicity of the ramification value polynomial is exactly
the sum of the local ramification indices minus one, grouped by value. -/
theorem ramificationValuePolynomial_multiplicity [DecidableEq K] [CharZero K] (g : K[X])
    (hg : 0<g.natDegree) (y : K) :
    rootMultiplicity y (ramificationValuePolynomial g) =
      ∑ a∈(g-C y).roots.toFinset, (rootMultiplicity a (g-C y)-1) := by
  have hp : g-C y≠0 := by
    intro h
    have hd := natDegree_sub_C (p:=g) (a:=y)
    rw [h,natDegree_zero] at hd
    omega
  let s := (g-C y).roots.toFinset
  let v := g.derivative.roots.filter (fun a => y=g.eval a)
  have hv : ∀ a∈v,a∈s := by
    intro a ha
    have he := (Multiset.mem_filter.mp ha).2
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (by
      simp [Polynomial.IsRoot,he]))
  have hcount : ∀ a∈s,v.count a=rootMultiplicity a (g-C y)-1 := by
    intro a ha
    have hr := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
    have he : y=g.eval a := by
      exact ((sub_eq_zero.mp (by simpa only [Polynomial.IsRoot,eval_sub,eval_C] using hr)) : g.eval a=y).symm
    
    dsimp only [v]
    rw [Multiset.count_filter_of_pos (p:=fun a => y=g.eval a) he,count_roots,← derivative_rootMultiplicity_of_root hr]
    simp
  rw [← count_roots]
  unfold ramificationValuePolynomial
  rw [roots_multiset_prod_X_sub_C,Multiset.count_map]
  change v.card=∑ a∈s, (rootMultiplicity a (g-C y)-1)
  rw [← Multiset.sum_count_eq_card hv]
  exact Finset.sum_congr rfl hcount

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramificationValuePolynomial_monic
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramificationValuePolynomial_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.ramificationValuePolynomial_multiplicity
