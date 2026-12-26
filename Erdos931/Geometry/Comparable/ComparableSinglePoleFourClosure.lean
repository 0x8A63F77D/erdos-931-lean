module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleMassScalar
public import Erdos931.Geometry.Comparable.ComparableTraceMass

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

theorem comparable_fourGrid_eq_range :
    (Finset.range 4).image (fun j : ℕ=>(j:ℂ))=({0,1,2,3}:Finset ℂ) := by
  rw [show Finset.range 4=({0,1,2,3}:Finset ℕ) by decide]
  simp

/-- Reflection of the early four-label polynomial preserves its degree
and all interval marks, while negating the leading coefficient. -/
theorem comparable_four_reflect_data (p : ℂ[X]) (hp : 0<p.natDegree) :
    (C (3:ℂ)-p).natDegree=p.natDegree ∧
    (C (3:ℂ)-p).leadingCoeff= -p.leadingCoeff ∧
    comparableIntervalMarks (C (3:ℂ)-p) 4=comparableIntervalMarks p 4 := by
  have hdeg : (C (3:ℂ)-p).natDegree=p.natDegree := by
    rw [sub_eq_add_neg,add_comm,natDegree_add_C,natDegree_neg]
  have hlc : (C (3:ℂ)-p).leadingCoeff= -p.leadingCoeff := by
    apply leadingCoeff_sub_of_degree_lt'
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hp)
  refine ⟨hdeg,hlc,?_⟩
  have hp' : 0<(C (3:ℂ)-p).natDegree := by rwa [hdeg]
  ext a
  rw [comparable_intervalMarks_mem_iff _ hp' 4,comparable_intervalMarks_mem_iff p hp 4]
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨3-j,by omega,?_⟩
    rw [eval_sub,eval_C] at he
    rw [Nat.cast_sub (show j≤3 by omega)]
    push_cast
    linear_combination -he
  · rintro ⟨j,hj,he⟩
    refine ⟨3-j,by omega,?_⟩
    rw [eval_sub,eval_C,he,Nat.cast_sub (show j≤3 by omega)]
    norm_num

/-- The reflected mass is exactly the diagonal mass of the reflected
early polynomial. No separate reflected matrix is needed. -/
theorem comparable_four_reflected_eq_diagonal (p g : ℂ[X]) :
    comparableFourReflectedMass p g =
      comparableDiagonalMass ({0,1,2,3}:Finset ℂ) (C (3:ℂ)-p) g := by
  unfold comparableFourReflectedMass comparableDiagonalMass
  have h :
      ((comparableMarks ({0,1,2,3}:Finset ℂ) g).filter
        (fun b=>p.eval b+g.eval b=3)) =
      ((comparableMarks ({0,1,2,3}:Finset ℂ) g).filter
        (fun a=>(C (3:ℂ)-p).eval a=g.eval a)) := by
    ext a
    simp only [Finset.mem_filter,eval_sub,eval_C]
    constructor
    · rintro ⟨ha,he⟩
      exact ⟨ha,by linear_combination -he⟩
    · rintro ⟨ha,he⟩
      exact ⟨ha,by linear_combination -he⟩
  rw [h]

/-- The reflected trace mass is the degree times the geometric sum
of the negated inverse leading ratio. -/
theorem comparable_four_reflected_trace_formula (p g : ℂ[X])
    (hp : 0<p.natDegree) (hg : 0<g.natDegree)
    (hdeg : p.natDegree=g.natDegree)
    (hshare : comparableIntervalMarks g 4⊆comparableIntervalMarks p 4)
    (s : ℝ) (hs : p.leadingCoeff/g.leadingCoeff=(s:ℂ)) :
    (comparableFourReflectedMass p g:ℝ)=
      (g.natDegree:ℝ)*∑ r∈Finset.range 4,(-s)^r := by
  obtain ⟨hd,hlc,hm⟩ := comparable_four_reflect_data p hp
  have hpR : 0<(C (3:ℂ)-p).natDegree := by rwa [hd]
  have hdR : (C (3:ℂ)-p).natDegree=g.natDegree := hd.trans hdeg
  have hsubR : comparableIntervalMarks g 4⊆comparableIntervalMarks (C (3:ℂ)-p) 4 := by rwa [hm]
  have hsR : (C (3:ℂ)-p).leadingCoeff/g.leadingCoeff=((-s:ℝ):ℂ) := by
    rw [hlc,neg_div,hs,Complex.ofReal_neg]
  have h := comparable_diagonal_trace_formula (C (3:ℂ)-p) g 4 hpR hg (by decide)
    hdR hsubR (-s) hsR
  rw [comparable_fourGrid_eq_range,← comparable_four_reflected_eq_diagonal,
    Fin.sum_univ_eq_sum_range (fun r:ℕ=>(-s)^r)] at h
  exact h

/-- The actual one-exclusive-point equal-degree four-label branch
cannot have inverse slope at least 2/3. All trace and residue charges
are computed on the same polynomial marked sets. -/
theorem comparable_singlePole_four_no_extra_of_s (p g : ℂ[X])
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree)
    (hsub : comparableIntervalMarks g 4⊆comparableIntervalMarks p 4)
    (hb : (comparableIntervalMarks p 4\comparableIntervalMarks g 4).card≤1)
    (hhole : ¬comparableComplete p g 4 0 ∨ ¬comparableComplete p g 4 3)
    (s : ℝ) (hs : (2/3:ℝ)≤s) (hsE : p.leadingCoeff/g.leadingCoeff=(s:ℂ)) : False := by
  have hg : 0<g.natDegree := by omega
  obtain ⟨a,ha,hshare⟩ := comparable_uncentered_unique_exclusive p g hp hg 4 (by decide)
    hsub hb hhole
  change a∈comparableMarks ((Finset.range 4).image (fun j : ℕ=>(j:ℂ))) p at ha
  change comparableMarks ((Finset.range 4).image (fun j : ℕ=>(j:ℂ))) g=
    (comparableMarks ((Finset.range 4).image (fun j : ℕ=>(j:ℂ))) p).erase a at hshare
  rw [comparable_fourGrid_eq_range] at ha hshare
  have hu := comparable_fourGrid_mass_bound p g a hp hdeg.symm ha hshare
  have hd := comparable_diagonal_trace_formula p g 4 hp hg (by decide) hdeg.symm hsub s hsE
  rw [comparable_fourGrid_eq_range,Fin.sum_univ_eq_sum_range (fun r:ℕ=>s^r),hdeg] at hd
  have hr := comparable_four_reflected_trace_formula p g hp hg hdeg.symm hsub s hsE
  rw [hdeg] at hr
  have htrace : ((comparableDiagonalMass ({0,1,2,3}:Finset ℂ) p g+
      comparableFourReflectedMass p g:ℕ):ℝ)=
      (p.natDegree:ℝ)*((∑ r∈Finset.range 4,s^r)+(∑ r∈Finset.range 4,(-s)^r)) := by
    rw [Nat.cast_add,hd,hr]
    ring
  exact comparable_four_trace_contradiction _ _ s hp hs hu htrace

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_eq_range
#print axioms Conjectures.Erdos.P931.comparable_four_reflect_data
#print axioms Conjectures.Erdos.P931.comparable_four_reflected_eq_diagonal
#print axioms Conjectures.Erdos.P931.comparable_four_reflected_trace_formula
#print axioms Conjectures.Erdos.P931.comparable_singlePole_four_no_extra_of_s
