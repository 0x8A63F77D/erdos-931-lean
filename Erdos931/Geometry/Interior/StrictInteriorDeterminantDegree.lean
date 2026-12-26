module
public import Erdos931.Geometry.Interior.StrictInteriorPrimitiveDegree
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Actual determinant obstruction from a primitive rational curve
A nonzero polynomial determinant which vanishes on the primitive curve
because of a genuine nonzero right-kernel vector bounds the early map
degree by the sum of the late-coordinate polynomial degrees.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
open scoped BigOperators
variable {K : Type*} [Field K] {a : ℕ}

@[expose] def strictBivEval (F G : RatFunc K) : K[X][X] →+* RatFunc K :=
  Polynomial.eval₂RingHom (aeval F).toRingHom G

theorem strictPrimitive_degree_of_bivEval (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : K[X][X]) (hP : P≠0) (hzero : strictBivEval F G P=0) :
    max F.num.natDegree F.denom.natDegree≤P.natDegree := by
  apply strictPrimitive_degree_of_bivariate F G hF hgen P hP
  rw [aeval_def,eval₂_map]
  have he : (algebraMap (IntermediateField.adjoin K {F}) (RatFunc K)).comp
      (strictEarlyCoeff F hF)=(aeval F).toRingHom := by
    exact RingHom.ext (fun p=>strictEarlyCoeff_eval F hF p)
  rw [he]
  exact hzero

theorem strictPolynomial_det_degree (P : Matrix (Fin a) (Fin a) K[X][X]) (m : ℕ)
    (hP : ∀ i j,(P i j).natDegree≤m) :
    P.det.natDegree≤a*m := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    ∑ i : Fin a,(P (σ i) i).natDegree≤∑ _i : Fin a,m :=
      Finset.sum_le_sum (fun i _=>hP (σ i) i)
    _=a*m := by simp

theorem strictPrimitive_det_degree_bound (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (P : Matrix (Fin a) (Fin a) K[X][X]) (m : ℕ)
    (hP : ∀ i j,(P i j).natDegree≤m) (hdet : P.det≠0)
    (w : Fin a→RatFunc K) (hw : w≠0)
    (hrow : ∀ i,∑ j,strictBivEval F G (P i j)*w j=0) :
    max F.num.natDegree F.denom.natDegree≤a*m := by
  let A := P.map (strictBivEval F G)
  have hsing : ¬ LinearIndependent (RatFunc K) A.col := by
    intro h
    apply hw
    rw [Fintype.linearIndependent_iff] at h
    have hs : ∑ j,w j • A.col j=0 := by
      funext i
      change (∑ j,w j • A.col j) i=0
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,A,Matrix.transpose_apply,Matrix.map_apply]
      simpa only [mul_comm] using hrow i
    funext i
    exact h w hs i
  have hzero : strictBivEval F G P.det=0 := by
    rw [RingHom.map_det]
    exact Matrix.det_eq_zero_of_not_linearIndependent_cols hsing
  exact (strictPrimitive_degree_of_bivEval F G hF hgen P.det hdet hzero).trans
    (strictPolynomial_det_degree P m hP)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictPrimitive_degree_of_bivEval
#print axioms Conjectures.Erdos.P931.strictPolynomial_det_degree
#print axioms Conjectures.Erdos.P931.strictPrimitive_det_degree_bound
