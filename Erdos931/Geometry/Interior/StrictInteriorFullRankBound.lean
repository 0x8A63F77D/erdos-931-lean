module
public import Erdos931.Geometry.Interior.StrictInteriorBivRows
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full-support rational rank yields a small actual polynomial relation
Independent rows are selected from the original polynomial space,
not by evaluating its rational row combinations on the curve.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {n m : ℕ}

/-- Full support rank of a polynomial kernel which actually vanishes
on the primitive curve implies the precise small-degree obstruction. -/
theorem strictTwistedSpan_fullRank_degree_bound
    (F G R : RatFunc K) (hF : ¬∃ c : K,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤) (hR : R≠0)
    (H : K[X]) (hH : H≠0) (N : Submodule K (StrictShiftIndex n m→K[X]))
    (hS : (strictTwistedActive H N).Nonempty)
    (hrank : (strictTwistedActive H N).card≤
      Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan H N))
    (hvan : ∀ p : N,∑ s : Fin (n+1),strictBivEval F G (strictRowBivPoly p.val s)*R^s.val=0) :
    max F.num.natDegree F.denom.natDegree≤(n+1)*(m-1) := by
  classical
  let S := strictTwistedActive H N
  let E : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V := strictTwistedSpan H N
  obtain ⟨r,hr,_,hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq (RatFunc (RatFunc K))
    (Set.range fun p : N=>strictTwistedRow H p.val)
  have hr' (i : Fin S.card) : ∃ p : N,strictTwistedRow H p.val=r (Fin.castLE hrank i) :=
    hr (Fin.castLE hrank i)
  choose p hp using hr'
  have hrowLI : LinearIndependent (RatFunc (RatFunc K)) (fun i : Fin S.card=>
      strictTwistedRow H (p i).val) := by
    have he : (fun i : Fin S.card=>strictTwistedRow H (p i).val)=r ∘ Fin.castLE hrank := funext hp
    rw [he]
    exact hLI.comp _ (Fin.castLE_injective hrank)
  let P : Matrix (Fin S.card) (Fin S.card) K[X][X] :=
    Matrix.of fun i j=>strictRowBivPoly (p i).val (E j).val
  let A := P.map (strictBivEmbed (K:=K))
  have hA : LinearIndependent (RatFunc (RatFunc K)) (fun i=>A i) := by
    rw [Fintype.linearIndependent_iff] at hrowLI ⊢
    intro c hc
    apply hrowLI c
    funext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    by_cases hs : s∈S
    · let j := E.symm ⟨s,hs⟩
      have hj : (E j).val=s := congrArg Subtype.val (E.apply_symm_apply ⟨s,hs⟩)
      have he := congrFun hc j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,A,P,Matrix.map_apply,Matrix.of_apply] at he
      rw [hj] at he
      simp only [strictTwistedRow_eq_biv]
      have hh' : ∑ i,c i*((strictOuterEmbed H)^s.val*strictBivEmbed (strictRowBivPoly (p i).val s))=
          (strictOuterEmbed H)^s.val*(∑ i,c i*strictBivEmbed (strictRowBivPoly (p i).val s)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hh',he,mul_zero]
    · apply Finset.sum_eq_zero
      intro i _
      rw [strictTwistedRow_eq_biv,strictRowBivPoly_zero_of_inactive H hH N (p i) s hs,map_zero,mul_zero,mul_zero]
  have hdetA : A.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_row_iff_isUnit.mp hA)).ne_zero
  have hdet : P.det≠0 := by
    intro hz
    apply hdetA
    change ((strictBivEmbed (K:=K)).mapMatrix P).det=0
    rw [← RingHom.map_det,hz,map_zero]
  have hw : (fun j : Fin S.card=>R^(E j).val.val)≠0 := by
    intro hz
    obtain ⟨s,hs⟩ := hS
    have he := congrFun hz (E.symm ⟨s,hs⟩)
    exact (pow_ne_zero _ hR) he
  have heval (i : Fin S.card) : ∑ j : Fin S.card,strictBivEval F G (P i j)*R^(E j).val.val=0 := by
    change ∑ j : Fin S.card,strictBivEval F G (strictRowBivPoly (p i).val (E j).val)*R^(E j).val.val=0
    rw [Equiv.sum_comp E (fun s : ↥S=>strictBivEval F G (strictRowBivPoly (p i).val s.val)*R^s.val.val)]
    rw [Finset.sum_coe_sort S (fun s : Fin (n+1)=>strictBivEval F G (strictRowBivPoly (p i).val s)*R^s.val)]
    rw [Finset.sum_subset (Finset.subset_univ S)]
    · exact hvan (p i)
    · intro s _ hs
      rw [strictRowBivPoly_zero_of_inactive H hH N (p i) s hs,map_zero,zero_mul]
  have hd := strictPrimitive_det_degree_bound F G hF hgen P (m-1)
    (fun i j=>strictRowBivPoly_degree (p i).val (E j).val) hdet _ hw heval
  have hc : S.card≤n+1 := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  exact hd.trans (Nat.mul_le_mul_right _ hc)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_fullRank_degree_bound
