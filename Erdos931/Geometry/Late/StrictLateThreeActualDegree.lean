module
public import Erdos931.Geometry.Late.StrictLateThreeVanishing

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- A genuine Y-free row is transported to the actual early coefficient
field and divided by the common root-product twist. -/
def strictLateThreeTwistedRow (k : ℕ) (F : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (p : StrictLateThreeIndex→K[X]) :
    (IntermediateField.adjoin K {F})[X] :=
  ∑ s : Fin 7,monomial s.val (strictEarlyCoeff F hF (p (s,0)*strictAPRootPoly k^s.val))

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem strictLateThreeTwistedRow_coeff (k : ℕ) (F : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (p : StrictLateThreeIndex→K[X]) (s : Fin 7) :
    (strictLateThreeTwistedRow k F hF p).coeff s.val=
      strictEarlyCoeff F hF (p (s,0)*strictAPRootPoly k^s.val) := by
  unfold strictLateThreeTwistedRow
  rw [finsetSum_coeff,Finset.sum_eq_single s]
  · simp
  · intro i _ hi
    rw [coeff_monomial_apply,ite_eq_right (fun h=>hi (Fin.ext h))]
  · simp

/-- The positive-dimensional kernel provides an actual nonzero
degree-six relation for T₀; consequently M≤12. -/
theorem strictLateThree_actual_degree (k : ℕ) (F G : InfinityPoleMap K) (hk : 22≤k)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0 → G.Q≠0)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels 3) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤) : F.M≤12 := by
  let N := strictLateThreeSpace (K:=K) k (strictLateThreeCap k F.M G.M)
  let _ : Nontrivial N := strictLateThreeSpace_nontrivial k F.M G.M F.M_pos hk
  obtain ⟨p,hp0⟩ := exists_ne (0:N)
  let P := strictLateThreeTwistedRow k F.map hF p.val
  have hP : P≠0 := by
    intro hz
    apply hp0
    apply Subtype.ext
    funext i
    have h := strictLateThreeTwistedRow_coeff k F.map hF p.val i.1
    change P.coeff _=_ at h
    rw [hz,coeff_zero] at h
    have hn := (map_eq_zero_iff _ (strictEarlyCoeff_injective F.map hF)).mp h.symm
    have he := (mul_eq_zero.mp hn).resolve_right (pow_ne_zero _ (strictAPRootPoly_monic k).ne_zero)
    have hi : i.2=0 := Subsingleton.elim _ _
    simpa [← hi] using he
  have hd : P.natDegree≤6 := by
    unfold P strictLateThreeTwistedRow
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  have hv := strictLateThree_vanishes k F G hp hj hinf hfin p
  have hT : aeval (strictTwistedActualRatio k 3 F.map G.map) P=0 := by
    unfold P strictLateThreeTwistedRow
    rw [map_sum]
    rw [Fintype.sum_prod_type] at hv
    simp only [Fin.sum_univ_one] at hv
    convert hv using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [aeval_monomial]
    change ((strictEarlyCoeff F.map hF (p.val (s,0)*strictAPRootPoly k^s.val)):RatFunc K)*
      strictTwistedActualRatio k 3 F.map G.map^s.val=_
    rw [strictEarlyCoeff_eval,map_mul,map_pow,strictTwistedActualRatio,div_pow,aeval_def]
    field_simp [pow_ne_zero _ (strictRootEval_nonzero k F.map hF)]
  have h := strictLateThree_absolute_degree k F G hF hG hFd hGd hmode hgen P hP hT
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateThreeTwistedRow_coeff
#print axioms Conjectures.Erdos.P931.strictLateThree_actual_degree
