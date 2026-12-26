module
public import Conjectures.Erdos.P931.LowerEndpointRamifiedValues
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantClosure

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- The pushforward derivative charge is exactly the multiplicity of
the actual critical-value polynomial. -/
theorem criticalCharge_eq_ramificationValuePolynomial_multiplicity
    (g : K[X]) (y : K) :
    criticalCharge g y=rootMultiplicity y (ramificationValuePolynomial g) := by
  unfold criticalCharge ramificationValuePolynomial
  rw [← count_roots,roots_multiset_prod_X_sub_C,Multiset.count_map]
  let v := g.derivative.roots.filter (fun a => y=g.eval a)
  change (∑ a∈g.derivative.roots.toFinset.filter (fun a=>g.eval a=y),
    rootMultiplicity a g.derivative)=v.card
  have hv : ∀ a∈v,a∈g.derivative.roots.toFinset.filter (fun a=>g.eval a=y) := by
    intro a ha
    obtain ⟨hm,he⟩ := Multiset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm,he.symm⟩
  rw [← Multiset.sum_count_eq_card hv]
  apply Finset.sum_congr rfl
  intro a ha
  have he := (Finset.mem_filter.mp ha).2.symm
  dsimp only [v]
  rw [Multiset.count_filter_of_pos (p:=fun a=>y=g.eval a) he,count_roots]
end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.criticalCharge_eq_ramificationValuePolynomial_multiplicity
