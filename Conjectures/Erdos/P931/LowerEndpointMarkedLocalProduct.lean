module
public import Conjectures.Erdos.P931.LowerEndpointLiftedFibre

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Ordered formal-branch difference product on a marked fibre. -/
@[expose] def branchCollisionProduct (f : K[X]) (s : Finset K) (lift : K→PowerSeries K) : PowerSeries K :=
  ∏ a∈s,∏ b∈s.erase a,
    ((f.map PowerSeries.C).eval (lift a)-(f.map PowerSeries.C).eval (lift b))

/-- Each pair with equal initial F-value contributes its actual
minimum early multiplicity. -/
@[expose] def branchCollisionWeight (f : K[X]) (s : Finset K) : ℕ :=
  ∑ a∈s,∑ b∈s.erase a, if f.eval a=f.eval b then
    min (rootMultiplicity a (f-C (f.eval a))) (rootMultiplicity b (f-C (f.eval a))) else 0

/-- The full marked fibre product is divisible by the required power of u.
No analytic inverse branches, branch labels or unproved interpolation
witnesses are needed. -/
theorem branchCollisionProduct_dvd (f : K[X]) (s : Finset K)
    (lift : K→PowerSeries K) (h : ∀ a∈s,PowerSeries.constantCoeff (lift a)=a) :
    PowerSeries.X^(branchCollisionWeight f s) ∣ branchCollisionProduct f s lift := by
  unfold branchCollisionWeight branchCollisionProduct
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro a ha
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro b hb
  by_cases he : f.eval a=f.eval b
  · rw [ite_eq_left he]
    exact fibre_branch_pair_dvd f a b (f.eval a) (lift a) (lift b)
      (h a ha) (h b (Finset.mem_erase.mp hb).2)
  · rw [ite_eq_right he,pow_zero]
    exact one_dvd _

/-- For a fully simple marked G-fibre the formal branches exist without
any extra assumption, exhaust the fibre, and satisfy the product order
bound simultaneously. -/
theorem simple_fibre_actual_collision_product [IsAlgClosed K]
    (f g : K[X]) (y : K) (hg : 0<g.natDegree)
    (hsimple : ∀ a∈(g-C y).roots,rootMultiplicity a (g-C y)=1) :
    let s := (g-C y).roots.toFinset
    let p := g.map PowerSeries.C-C (PowerSeries.C y+PowerSeries.X)
    ∃ lift : K→PowerSeries K,
      (∀ a∈s,PowerSeries.constantCoeff (lift a)=a) ∧
      (∀ a∈s,p.IsRoot (lift a)) ∧ p.roots=s.val.map lift ∧ p.Splits ∧
      PowerSeries.X^(branchCollisionWeight f s) ∣ branchCollisionProduct f s lift := by
  intro s p
  obtain ⟨lift,hc,hr,he,hSplit⟩ := lifted_simple_fibre_complete g y hg hsimple
  exact ⟨lift,hc,hr,he,hSplit,branchCollisionProduct_dvd f s lift hc⟩

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.branchCollisionProduct_dvd
#print axioms Conjectures.Erdos.P931.LowerEndpoint.simple_fibre_actual_collision_product
