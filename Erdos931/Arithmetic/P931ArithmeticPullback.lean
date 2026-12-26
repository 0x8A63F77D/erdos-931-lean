module
public import Erdos931.Foundations.OfficialBoundsConsumer
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Set.Finite.Lattice

/-! Independent nonconstant polynomial substitutions preserve the nonzero
exceptional equation supplied by the actual official height theorem. -/

public section
noncomputable section

namespace P931.UpstreamRadical
open Polynomial

theorem polynomial_eval_range_infinite (p : ℚ[X]) (hp : 0 < p.natDegree) :
    (Set.range p.eval).Infinite := by
  intro h
  have hi : (p.eval '' (Set.univ : Set ℚ)).Finite := by
    simpa only [Set.image_univ] using h
  have hf : (Set.univ : Set ℚ).Finite := by
    apply Set.Finite.of_finite_fibers p.eval hi
    intro a _
    have hn : p ≠ Polynomial.C a := by
      intro he
      rw [he, Polynomial.natDegree_C] at hp
      exact (Nat.lt_irrefl 0) hp
    rw [Polynomial.preimage_eval_singleton hn]
    exact ((p - Polynomial.C a).rootSet_finite ℚ).inter_of_right _
  exact Set.infinite_univ hf

def polynomialPullback {ι : Type} (R : ι → ℚ[X]) (P : MvPolynomial ι ℚ) :
    MvPolynomial ι ℚ :=
  MvPolynomial.aeval (fun i => (R i).toMvPolynomial i) P

theorem polynomialPullback_eval {ι : Type} (R : ι → ℚ[X]) (P : MvPolynomial ι ℚ)
    (x : ι → ℚ) :
    MvPolynomial.aeval x (polynomialPullback R P) =
      MvPolynomial.aeval (fun i => (R i).eval (x i)) P := by
  unfold polynomialPullback
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => MvPolynomial.aeval x ((R i).toMvPolynomial i)) =
      (fun i => (R i).eval (x i)) := by
    funext i
    simp only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_toMvPolynomial]
  rw [h]

theorem polynomialPullback_ne_zero {ι : Type} (R : ι → ℚ[X])
    (hR : ∀ i, 0 < (R i).natDegree) (P : MvPolynomial ι ℚ) (hP : P ≠ 0) :
    polynomialPullback R P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext_set (fun i => Set.range (R i).eval)
    (fun i => polynomial_eval_range_infinite (R i) (hR i))
  intro z hz
  have hh : ∀ i, ∃ t, (R i).eval t = z i := fun i => hz i (Set.mem_univ i)
  choose x hx using hh
  have he := congrArg (fun Q : MvPolynomial ι ℚ => MvPolynomial.aeval x Q) h
  rw [polynomialPullback_eval, map_zero] at he
  rw [show (fun i => (R i).eval (x i)) = z from funext hx] at he
  simpa only [MvPolynomial.aeval_eq_eval, map_zero] using he

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.polynomial_eval_range_infinite
#print axioms P931.UpstreamRadical.polynomialPullback_eval
#print axioms P931.UpstreamRadical.polynomialPullback_ne_zero
