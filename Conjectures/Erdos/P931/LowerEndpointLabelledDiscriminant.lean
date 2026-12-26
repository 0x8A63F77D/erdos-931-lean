module
public import Conjectures.Erdos.P931.LowerEndpointFibreDiscriminant
public import Conjectures.Erdos.P931.LowerEndpointMarkedLocalProduct

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K E A : Type*} [Field K] [Field E] [Algebra K E]
  [IsAlgClosed E] [CharZero E] [DecidableEq E] [DecidableEq A]

/-- Formula indexed by labelled roots, including repeated F-values.
The erase operation acts on the root labels, not on distinct values. -/
theorem fibreCollisionResultant_labelled
    (f g : K[X]) (y : E) (hg : 0<g.natDegree)
    (s : Finset A) (lift : A→E)
    (hr : (g.map (algebraMap K E)-C y).roots=s.val.map lift) :
    let c := (algebraMap K E g.leadingCoeff)^f.natDegree
    Polynomial.aeval y (fibreCollisionResultant f g)=
      (c^(g.natDegree-1)*c^s.card) *
      ∏ a∈s,∏ b∈s.erase a,(Polynomial.aeval (lift a) f-Polynomial.aeval (lift b) f) := by
  intro c
  have e := fibreCollisionResultant_specialize f g y hg
  rw [hr,Multiset.map_map] at e
  let v : A→E := fun a=>Polynomial.aeval (lift a) f
  change Polynomial.aeval y (fibreCollisionResultant f g)=
    c^(g.natDegree-1)*((s.val.map v).map
      (fun a=>c*(((s.val.map v).erase a).map (fun b=>a-b)).prod)).prod at e
  rw [e,Multiset.map_map]
  have hprod :
      (s.val.map (fun a=>c*(((s.val.map v).erase (v a)).map (fun b=>v a-b)).prod)).prod =
        ∏ a∈s,c*∏ b∈s.erase a,(v a-v b) := by
    change (∏ a∈s,c*(((s.val.map v).erase (v a)).map (fun b=>v a-b)).prod) = _
    apply Finset.prod_congr rfl
    intro a ha
    rw [← Multiset.map_erase_of_mem v s.val (show a∈s.val from ha),Multiset.map_map]
    rfl
  simp only [Function.comp_apply]
  rw [hprod,Finset.prod_mul_distrib,Finset.prod_const]
  ring

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fibreCollisionResultant_labelled
