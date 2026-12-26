module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleCenter
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint FiberNewtonTrace Matrix
open scoped BigOperators

/-- Matrix entries are actual late fibre multiplicities at the indicated
early labels. This is the unnormalized stochastic matrix. -/
@[expose] def comparableTraceMatrix (p g : ℂ[X]) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun j i => ∑ a∈(g-C (j.val:ℂ)).roots.toFinset.filter (fun a=>p.eval a=(i.val:ℂ)),
    (rootMultiplicity a (g-C (j.val:ℂ)):ℂ)

theorem comparable_traceMatrix_monomial (p g : ℂ[X]) (k : ℕ)
    (hp : 0<p.natDegree)
    (hshare : comparableIntervalMarks g k⊆comparableIntervalMarks p k)
    (j r : Fin k) :
    (comparableTraceMatrix p g k * vandermonde (fun i : Fin k=>(i.val:ℂ))) j r =
      actualFibreTrace g 0 (p^r.val) (j.val:ℂ) := by
  classical
  rw [Matrix.mul_apply,actualFibreTrace_eq_sum]
  simp only [comparableTraceMatrix,vandermonde_apply,fibrePolynomial,pow_zero,mul_one,eval_pow]
  simp_rw [Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have ham : a∈comparableIntervalMarks g k :=
    Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,ha⟩
  obtain ⟨i,hi,he⟩ := (comparable_intervalMarks_mem_iff p hp k a).mp (hshare ham)
  let b : Fin k := ⟨i,hi⟩
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp [b,he]
  · intro c _ hne
    have hn : p.eval a≠(c.val:ℂ) := by
      intro h
      apply hne
      apply Fin.ext
      exact Nat.cast_injective (he.symm.trans h).symm
    simp [hn]

/-- The trace polynomial of a power of an equal-degree polynomial has
the exact corresponding leading coefficient; the constant power is
handled directly. -/
theorem comparable_trace_power_poly (p g : ℂ[X]) (hg : 0<g.natDegree)
    (hdeg : p.natDegree=g.natDegree) (r : ℕ) :
    ∃ T : ℂ[X],T.natDegree≤r ∧
      T.coeff r=(g.natDegree:ℂ)*(p.leadingCoeff/g.leadingCoeff)^r ∧
      ∀ v,T.eval v=actualFibreTrace g 0 (p^r) v := by
  classical
  by_cases hr : r=0
  · subst r
    refine ⟨C (g.natDegree:ℂ),by simp,by simp,?_⟩
    intro v
    rw [actualFibreTrace_eq_sum]
    simp only [eval_C,pow_zero,eval_one,mul_one,fibrePolynomial]
    exact_mod_cast (polynomialFiber_degree g v).symm
  · have hr' : 0<r := Nat.pos_of_ne_zero hr
    obtain ⟨T,hT,hc,hE⟩ := actualFibreTrace_coeff g (p^r) 0 r hg hr'
      (by rw [natDegree_pow,hdeg,Nat.mul_comm]; simp)
    refine ⟨T,hT,?_,hE⟩
    rw [hc,Nat.sub_zero,← hdeg,Nat.mul_comm p.natDegree r,← natDegree_pow,coeff_natDegree,leadingCoeff_pow,hdeg,div_pow,div_eq_mul_inv,inv_pow]
    ring

/-- Matrix trace is invariant under the actual Vandermonde conjugacy
from monomial values to monomial coefficients. No spectral hypothesis
is left as an extra assumption. -/
theorem comparable_trace_conjugacy (p g : ℂ[X]) (k : ℕ)
    (hp : 0<p.natDegree) (hg : 0<g.natDegree)
    (hdeg : p.natDegree=g.natDegree)
    (hshare : comparableIntervalMarks g k⊆comparableIntervalMarks p k) :
    Matrix.trace (comparableTraceMatrix p g k)=
      ∑ r : Fin k,(g.natDegree:ℂ)*(p.leadingCoeff/g.leadingCoeff)^r.val := by
  classical
  let T : Fin k→ℂ[X] := fun r=>(comparable_trace_power_poly p g hg hdeg r.val).choose
  have hT (r : Fin k) := (comparable_trace_power_poly p g hg hdeg r.val).choose_spec
  let B : Matrix (Fin k) (Fin k) ℂ := fun i r=>(T r).coeff i.val
  let V := vandermonde (fun i : Fin k=>(i.val:ℂ))
  let A := comparableTraceMatrix p g k
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr (fun i j h=>Fin.ext (Nat.cast_injective h)))
  have he : A*V=V*B := by
    ext j r
    rw [comparable_traceMatrix_monomial p g k hp hshare j r,← (hT r).2.2]
    rw [Matrix.mul_apply]
    simp only [V,B,vandermonde_apply]
    rw [eval_eq_sum_range' (by exact lt_of_le_of_lt (hT r).1 r.isLt),← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hA : A=V*B*V⁻¹ := by
    rw [← he,Matrix.mul_nonsing_inv_cancel_right _ _ hV]
  change Matrix.trace A=_
  rw [hA,Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hV,one_mul]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro r _
  exact (hT r).2.1

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_traceMatrix_monomial
#print axioms Conjectures.Erdos.P931.comparable_trace_power_poly
#print axioms Conjectures.Erdos.P931.comparable_trace_conjugacy
