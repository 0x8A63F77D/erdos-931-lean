module
public import Erdos931.Geometry.Interior.StrictInteriorDeterminantDegree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {E L : Type*} [Field E] [Field L]

/-- A bounded-degree Sylvester determinant over E[Y] has the exact
rectangular elimination bound needed for the late-four kernel. -/
theorem strictLateFour_resultant_degree (P Q : E[X][X]) (m : ℕ)
    (hp : ∀ i,(P.coeff i).natDegree≤m)
    (hq : ∀ i,(Q.coeff i).natDegree≤m) :
    (P.resultant Q).natDegree≤(P.natDegree+Q.natDegree)*m := by
  classical
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    ∑ i : Fin (P.natDegree+Q.natDegree),
        ((P.sylvester Q P.natDegree Q.natDegree) (σ i) i).natDegree
        ≤ ∑ _i : Fin (P.natDegree+Q.natDegree),m := by
      apply Finset.sum_le_sum
      intro i _
      induction i using Fin.addCases with
      | left j =>
        simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
        split_ifs
        · apply hq
        · simp
      | right j =>
        simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
        split_ifs
        · apply hp
        · simp
    _= _ := by simp

/-- If evaluation at the late coordinate has no nonzero relation of
degree ≤36, two actual vanishing six-by-three rows cannot be coprime
over E(Y).  This lemma avoids evaluating rational functions in Y. -/
theorem strictLateFour_resultant_not_coprime
    (φ : E[X]→+*L) (r : L)
    (hsmall : ∀ p : E[X],p≠0 → p.natDegree≤36 → φ p≠0)
    (P Q : E[X][X]) (hP : P≠0) (hQ : Q≠0)
    (hp : P.natDegree≤6) (hq : Q.natDegree≤6)
    (hp' : ∀ i,(P.coeff i).natDegree≤3)
    (hq' : ∀ i,(Q.coeff i).natDegree≤3)
    (hzP : (P.map φ).eval r=0) (hzQ : (Q.map φ).eval r=0) :
    ¬ IsCoprime (P.map (algebraMap E[X] (RatFunc E)))
      (Q.map (algebraMap E[X] (RatFunc E))) := by
  intro hc
  let ψ := algebraMap E[X] (RatFunc E)
  have hi : Function.Injective ψ := RatFunc.algebraMap_injective E
  have hres := Polynomial.resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
    Polynomial.resultant_map_map] at hres
  have hn : P.resultant Q≠0 := by
    intro h
    exact hres (by simp [h])
  have hd := strictLateFour_resultant_degree P Q 3 hp' hq'
  have hsep := hsmall _ hn (by omega : (P.resultant Q).natDegree≤36)
  have hmapP : (P.map φ).natDegree=P.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (hsmall _ (leadingCoeff_ne_zero.mpr hP) (by rw [← coeff_natDegree]; exact (hp' _).trans (by decide)))
  have hmapQ : (Q.map φ).natDegree=Q.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (hsmall _ (leadingCoeff_ne_zero.mpr hQ) (by rw [← coeff_natDegree]; exact (hq' _).trans (by decide)))
  have hnP : P.map φ≠0 := by
    intro h
    have h' := hsmall _ (leadingCoeff_ne_zero.mpr hP) (by rw [← coeff_natDegree]; exact (hp' _).trans (by decide) : P.leadingCoeff.natDegree≤36)
    rw [← coeff_natDegree,← coeff_map,h] at h'
    exact h' rfl
  have hnc : ¬ IsCoprime (P.map φ) (Q.map φ) := by
    rintro ⟨a,b,hab⟩
    have he := congrArg (eval r) hab
    simp [eval_add,eval_mul,hzP,hzQ] at he
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl hnP,hnc⟩
  rw [hmapP,hmapQ,Polynomial.resultant_map_map] at hz
  exact hsep hz

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateFour_resultant_degree
#print axioms Conjectures.Erdos.P931.strictLateFour_resultant_not_coprime
