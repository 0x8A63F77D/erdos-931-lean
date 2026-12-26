module
public import Erdos931.Foundations.P931ExceptionalEquation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Fixed prime supports are handled by the proved official joint radical
bound on a singleton. Adjacent positive integers x,x+1 give z=-x and
1-z=x+1, so no new S-unit theorem or Siegel assumption is required. -/

public section
noncomputable section
namespace P931.UpstreamRadical
open Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem finite_adjacent_supported (s : Finset ℕ) :
    {x : ℤ | 1 ≤ x ∧ ∀ p : ℕ, p.Prime →
      ((p : ℤ) ∣ x ∨ (p : ℤ) ∣ x+1) → p ∈ s}.Finite := by
  classical
  obtain ⟨P,hP,C,hC⟩ := official_primeSum_bound Unit (1/2 : ℝ) (by norm_num)
  let e := MvPolynomial.uniqueAlgEquiv ℚ Unit
  let q : ℚ[X] := e P
  have hq : q ≠ 0 := by
    intro h
    apply hP
    apply e.injective
    rw [map_zero]
    exact h
  obtain ⟨a,ha⟩ := q.exists_min_root hq
  let M : ℝ := (∑ p ∈ s, Real.log (p:ℝ)) + C*cost 1 ℚ
  obtain ⟨N,hN⟩ := exists_nat_ge (max (-(a:ℝ)) (Real.exp (2*M)))
  apply (Set.finite_Icc (1 : ℤ) (N : ℤ)).subset
  intro x hx
  obtain ⟨hx,hs⟩ := hx
  refine ⟨hx,?_⟩
  have hxp : 0 < (x : ℚ) := by exact_mod_cast (show (0:ℤ) < x by omega)
  let z : Unit → ℚ := fun _ => -(x:ℚ)
  have h0 : ∀ i, z i ≠ 0 := fun _ => neg_ne_zero.mpr hxp.ne'
  have h1 : ∀ i, z i ≠ 1 := by
    intro i h
    change -(x:ℚ) = 1 at h
    linarith
  have hEval : q.eval (-(x:ℚ)) = MvPolynomial.aeval z P := by
    simpa only [q,e,z, Polynomial.eval₂_id, MvPolynomial.eval₂_id,
      MvPolynomial.aeval_eq_eval] using
      (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := P) (φ := RingHom.id ℚ) (a := -(x:ℚ)))
  have hle : (x:ℝ) ≤ max (-(a:ℝ)) (Real.exp (2*M)) := by
    by_cases hzero : MvPolynomial.aeval z P = 0
    · have hroot : q.IsRoot (-(x:ℚ)) := hEval.trans hzero
      have hqa := ha _ hroot
      have hxa : (x:ℝ) ≤ -(a:ℝ) := by
        have h' : (x:ℚ) ≤ -a := by linarith
        exact_mod_cast h'
      exact hxa.trans (le_max_left _ _)
    · have hgood : ∀ v : FinPlace ℚ, v.resPrime.val ∉ s →
          jointRad z (Place.fin v) = 0 := by
        intro v hv
        have hnx : ¬ (v.resPrime.val : ℤ) ∣ x :=
          fun hd => hv (hs _ v.resPrime.property (Or.inl hd))
        have hnx1 : ¬ (v.resPrime.val : ℤ) ∣ x+1 :=
          fun hd => hv (hs _ v.resPrime.property (Or.inr hd))
        unfold jointRad
        apply ite_eq_left
        intro i
        change v.abv (-(x:ℚ)) = 1 ∧ v.abv (1 - -(x:ℚ)) = 1
        rw [v.abv.map_neg]
        refine ⟨(int_abv_eq_one_iff v x).mpr hnx,?_⟩
        simpa [sub_neg_eq_add, add_comm] using (int_abv_eq_one_iff v (x+1)).mpr hnx1
      have h := hC z hzero h0 h1 s hgood
      have hh : (1-(1/2 : ℝ))*height (-(x:ℚ)) ≤ M := by simpa [z,M] using h
      have hxr : 0 < (x:ℝ) := by exact_mod_cast (show (0:ℤ) < x by omega)
      have hlog : Real.log (x:ℝ) ≤ height (-(x:ℚ)) := by
        simpa [abs_of_pos hxr] using rat_height_lower (-(x:ℚ)) (h0 ())
      have hl : Real.log (x:ℝ) ≤ 2*M := by linarith
      exact ((Real.log_le_iff_le_exp hxr).mp hl).trans (le_max_right _ _)
  exact_mod_cast (hle.trans hN)

theorem finite_consecutive_supported (k : ℕ) (hk : 2 ≤ k) (s : Finset ℕ) :
    {x : ℤ | 1 ≤ x ∧ ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ consecutiveBlock k x → p ∈ s}.Finite := by
  apply (finite_adjacent_supported s).subset
  rintro x ⟨hx,hs⟩
  refine ⟨hx,?_⟩
  intro p hp hd
  apply hs p hp
  rw [consecutiveBlock_eq]
  rcases hd with hd | hd
  · apply hd.trans
    simpa using (Finset.dvd_prod_of_mem (fun i : ℕ => x+(i:ℤ))
      (Finset.mem_range.mpr (show 0 < k by omega)))
  · apply hd.trans
    simpa using (Finset.dvd_prod_of_mem (fun i : ℕ => x+(i:ℤ))
      (Finset.mem_range.mpr (show 1 < k by omega)))

theorem consecutiveBlock_pos (k : ℕ) (x : ℤ) (hx : 1 ≤ x) :
    0 < consecutiveBlock k x := by
  rw [consecutiveBlock_eq]
  exact Finset.prod_pos fun i _ => by
    have hi : 0 ≤ (i:ℤ) := Int.natCast_nonneg i
    omega

theorem finite_fixed_coordinate (k : Fin 2 → ℕ) (hk : ∀ i, 2 ≤ k i)
    (i j : Fin 2) (hij : i ≠ j) (a : ℤ) :
    {x : Fin 2 → ℤ | (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x i = a}.Finite := by
  classical
  by_cases ha : 1 ≤ a
  · let s := (consecutiveBlock (k i) a).natAbs.primeFactors
    have hn : consecutiveBlock (k i) a ≠ 0 := (consecutiveBlock_pos _ _ ha).ne'
    apply Set.Finite.of_finite_image (f := fun x : Fin 2 → ℤ => x j)
    · apply (finite_consecutive_supported (k j) (hk j) s).subset
      rintro y ⟨x,⟨hx,hs,hxi⟩,rfl⟩
      refine ⟨hx j,?_⟩
      intro p hp hd
      have hi := (hs j i p hp).mp hd
      rw [hxi] at hi
      exact Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp hi,by simpa using hn⟩
    · intro x hx y hy hxy
      funext l
      have hl : l = i ∨ l = j := by
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
      rcases hl with rfl | rfl
      · exact hx.2.2.trans hy.2.2.symm
      · exact hxy
  · apply Set.finite_empty.subset
    intro x hx
    have hi := hx.1 i
    rw [hx.2.2] at hi
    exact (ha hi).elim

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.finite_adjacent_supported
#print axioms P931.UpstreamRadical.finite_consecutive_supported
#print axioms P931.UpstreamRadical.finite_fixed_coordinate
