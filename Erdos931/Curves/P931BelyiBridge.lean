module
public import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The upstream Belyi theorem gives the rational marked-fibre polynomial.
This module only connects that existing result to P931's consecutive labels. -/
noncomputable section

namespace P931.UpstreamBelyi

open Polynomial

@[expose] public def label (i : ℕ) : ℚ := -(i : ℚ)

public def U (k : ℕ) : ℚ[X] := Lagrange.nodal (Finset.range k) label

private theorem label_injective : Function.Injective label := by
  intro i j h
  have h' : (i : ℚ) = (j : ℚ) := neg_injective h
  exact_mod_cast h'

public theorem U_eq (k : ℕ) : U k = ∏ i ∈ Finset.range k, (X - C (label i)) := by
  rw [U, Lagrange.nodal_eq]

public theorem U_degree (k : ℕ) : (U k).natDegree = k := by
  simp [U]

public theorem U_nonzero (k : ℕ) : U k ≠ 0 :=
  Lagrange.nodal_ne_zero

private theorem nodal_dvd_of_roots (s : Finset ℕ) (p : ℚ[X])
    (h : ∀ i ∈ s, p.eval (label i) = 0) :
    Lagrange.nodal s label ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have hroot : p.IsRoot (label i) := h i (Finset.mem_insert_self i s)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    have hqroot : ∀ j ∈ s, q.eval (label j) = 0 := by
      intro j hj
      have hzero := h j (Finset.mem_insert_of_mem hj)
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hzero
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (label_injective.ne hji))
    obtain ⟨r, hr⟩ := ih q hqroot
    rw [Lagrange.nodal_insert_eq_nodal hi]
    exact ⟨r, by rw [hq, hr, mul_assoc]⟩

public theorem U_dvd_of_roots (k : ℕ) (p : ℚ[X])
    (h : ∀ i < k, p.eval (label i) = 0) : U k ∣ p :=
  nodal_dvd_of_roots (Finset.range k) p
    (fun i hi => h i (Finset.mem_range.mp hi))

/-- Exact rational Belyi polynomial on the consecutive labels 0,-1,...,1-k.
No new Belyi existence proof is used. The residual factor has the expected degree. -/
public theorem exists_belyi_consecutive (k : ℕ) :
    ∃ R E V : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      E = U k * V ∧ V ≠ 0 ∧ V.natDegree = R.natDegree + 1 - k := by
  classical
  let K := AlgebraicClosure ℚ
  let S : Finset K := (Finset.range k).image (fun i => algebraMap ℚ K (label i))
  obtain ⟨R, E, hR, hE, hEq, hPow, hS⟩ :=
    OAI.NumberTheory.Vojta.Unbounded.exists_belyi S
  have hroots : ∀ i < k, E.eval (label i) = 0 := by
    intro i hi
    have hmem : algebraMap ℚ K (label i) ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    have hz := hS _ hmem
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, ← map_zero (algebraMap ℚ K)] at hz
    exact (algebraMap ℚ K).injective hz
  obtain ⟨V, hV⟩ := U_dvd_of_roots k E hroots
  have hEnz : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hVnz : V ≠ 0 := right_ne_zero_of_mul (hV ▸ hEnz)
  have hdeg : E.natDegree = k + V.natDegree := by
    rw [hV, Polynomial.natDegree_mul (U_nonzero k) hVnz, U_degree]
  exact ⟨R, E, V, hR, hE, hEq, hPow, hV, hVnz, by omega⟩

end P931.UpstreamBelyi

#check OAI.NumberTheory.Vojta.Unbounded.exists_belyi
#print axioms OAI.NumberTheory.Vojta.Unbounded.exists_belyi
#print axioms P931.UpstreamBelyi.U_degree
#print axioms P931.UpstreamBelyi.U_dvd_of_roots
#print axioms P931.UpstreamBelyi.exists_belyi_consecutive
