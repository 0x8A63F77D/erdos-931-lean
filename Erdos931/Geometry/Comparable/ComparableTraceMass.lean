module
public import Erdos931.Geometry.Comparable.ComparableTraceMatrix
public import Erdos931.Geometry.Comparable.ComparableSinglePoleDiagonalMass

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint Matrix
open scoped BigOperators

/-- The diagonal of the genuine trace matrix counts exactly the
multiplicities on the actual geometric diagonal. -/
theorem comparable_trace_diagonal_mass (p g : ℂ[X]) (k : ℕ)
    (hg : 0<g.natDegree) (hk : 0<k) :
    Matrix.trace (comparableTraceMatrix p g k)=
      (comparableDiagonalMass ((Finset.range k).image (fun j : ℕ=>(j:ℂ))) p g:ℂ) := by
  classical
  let I := (Finset.range k).image (fun j : ℕ=>(j:ℂ))
  let V := comparableIntervalMarks g k
  unfold Matrix.trace comparableTraceMatrix comparableDiagonalMass
  rw [comparable_uncentered_marks g hg k hk,Nat.cast_sum]
  change (∑ j : Fin k,∑ a∈(g-C (j.val:ℂ)).roots.toFinset.filter (fun a=>p.eval a=(j.val:ℂ)),
    (rootMultiplicity a (g-C (j.val:ℂ)):ℂ))=
    ∑ a∈V.filter (fun a=>p.eval a=g.eval a),(comparableMultiplicity g a:ℂ)
  -- partition the filtered mark set by the actual late label
  unfold V comparableIntervalMarks
  rw [Finset.filter_biUnion]
  have hdis : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j=>(g-C (j:ℂ)).roots.toFinset.filter (fun a=>p.eval a=g.eval a)) := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro a ha hb
    have e := comparable_fibre_eval g hg _ _ (Finset.mem_filter.mp ha).1
    have f := comparable_fibre_eval g hg _ _ (Finset.mem_filter.mp hb).1
    exact hij (Nat.cast_injective (e.symm.trans f))
  rw [Finset.sum_biUnion hdis,
    Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑ a∈(g-C (j:ℂ)).roots.toFinset.filter
      (fun a=>p.eval a=(j:ℂ)),(rootMultiplicity a (g-C (j:ℂ)):ℂ))]
  apply Finset.sum_congr rfl
  intro j _
  have hsets : (g-C (j:ℂ)).roots.toFinset.filter (fun a=>p.eval a=(j:ℂ))=
      (g-C (j:ℂ)).roots.toFinset.filter (fun a=>p.eval a=g.eval a) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha,he⟩
      exact ⟨ha,he.trans (comparable_fibre_eval g hg _ _ ha).symm⟩
    · rintro ⟨ha,he⟩
      exact ⟨ha,he.trans (comparable_fibre_eval g hg _ _ ha)⟩
  rw [hsets]
  apply Finset.sum_congr rfl
  intro a ha
  rw [comparableMultiplicity,comparable_fibre_eval g hg _ _ (Finset.mem_filter.mp ha).1]

/-- Real-valued diagonal mass equals the finite geometric sum of the
leading ratio, with the degree factor retained. -/
theorem comparable_diagonal_trace_formula (p g : ℂ[X]) (k : ℕ)
    (hp : 0<p.natDegree) (hg : 0<g.natDegree) (hk : 0<k)
    (hdeg : p.natDegree=g.natDegree)
    (hshare : comparableIntervalMarks g k⊆comparableIntervalMarks p k)
    (s : ℝ) (hs : p.leadingCoeff/g.leadingCoeff=(s:ℂ)) :
    (comparableDiagonalMass ((Finset.range k).image (fun j : ℕ=>(j:ℂ))) p g:ℝ)=
      (g.natDegree:ℝ)*∑ r : Fin k,s^r.val := by
  have e := comparable_trace_conjugacy p g k hp hg hdeg hshare
  rw [comparable_trace_diagonal_mass p g k hg hk,hs] at e
  rw [← Finset.mul_sum] at e
  exact_mod_cast e

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_trace_diagonal_mass
#print axioms Conjectures.Erdos.P931.comparable_diagonal_trace_formula
