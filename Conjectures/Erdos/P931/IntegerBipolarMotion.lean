module
public import Conjectures.Erdos.P931.IntegerBipolarInterleaving
public import Mathlib.Order.Interval.Finset.Fin

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

theorem same_ordered_enumeration {n : ℕ} (D E : Fin n→ℝ)
    (hD : Monotone D) (hE : Monotone E)
    (he : Finset.univ.val.map D=Finset.univ.val.map E) : D=E := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' (r:=(·≤·))
  · exact List.pairwise_ofFn.mpr (fun _ _ h=>hD h.le)
  · exact List.pairwise_ofFn.mpr (fun _ _ h=>hE h.le)
  · rw [Fin.univ_val_map,Fin.univ_val_map] at he
    exact Multiset.coe_eq_coe.mp he

/-- The two root multisets have a common ordered derivative
separator. In particular unmatched roots on opposite levels
are strictly ordered by their index. -/
theorem integerBipolar_two_interleaving
    (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree=n+2)
    (a b : ℝ) (hab : a≠b)
    (ha : (P-C a).Splits) (hb : (P-C b).Splits) :
    ∃ A B : Fin (n+2)→ℝ, Monotone A ∧ Monotone B ∧
      Finset.univ.val.map A=(P-C a).roots ∧ Finset.univ.val.map B=(P-C b).roots ∧
      (∀ i,P.eval (A i)=a) ∧ (∀ i,P.eval (B i)=b) ∧
      ∀ i j,i<j→A i<B j ∧ B i<A j := by
  have hpos : 0<P.natDegree := by omega
  have hD := derivative_roots_nodup_of_two_split P a b hab hpos ha hb
  obtain ⟨A,D,hA,hDs,hAe,hDe,hsepA⟩ := integerBipolar_interleaving (P-C a) n
    (by rwa [natDegree_sub_C]) ha (by simpa only [derivative_sub,derivative_C,sub_zero] using hD)
  obtain ⟨B,E,hB,hEs,hBe,hEe,hsepB⟩ := integerBipolar_interleaving (P-C b) n
    (by rwa [natDegree_sub_C]) hb (by simpa only [derivative_sub,derivative_C,sub_zero] using hD)
  have hDE : D=E := by
    apply same_ordered_enumeration D E hDs.monotone hEs.monotone
    simp only [hDe,hEe,derivative_sub,derivative_C,sub_zero]
  subst E
  have hpa : P-C a≠0 := by intro h; have e := congrArg natDegree h; rw [natDegree_sub_C,hdeg,natDegree_zero] at e; omega
  have hpb : P-C b≠0 := by intro h; have e := congrArg natDegree h; rw [natDegree_sub_C,hdeg,natDegree_zero] at e; omega
  have hAv (i : Fin (n+2)) : P.eval (A i)=a := by
    have hmem : A i∈(P-C a).roots := by rw [← hAe]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    simpa [IsRoot,sub_eq_zero] using (mem_roots hpa).mp hmem
  have hBv (i : Fin (n+2)) : P.eval (B i)=b := by
    have hmem : B i∈(P-C b).roots := by rw [← hBe]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    simpa [IsRoot,sub_eq_zero] using (mem_roots hpb).mp hmem
  have hne (i j : Fin (n+2)) : A i≠B j := by
    intro h
    exact hab ((hAv i).symm.trans ((congrArg (fun x=>P.eval x) h).trans (hBv j)))
  refine ⟨A,B,hA,hB,hAe,hBe,hAv,hBv,?_⟩
  intro i j hij
  let e : Fin (n+1) := ⟨i.val,by have := j.isLt; change i.val < j.val at hij; omega⟩
  have hei : e.castSucc=i := Fin.ext rfl
  have hej : e.succ≤j := by change i.val+1 ≤ j.val; exact hij
  have h1 := ((hsepA e).1.trans (hsepB e).2).trans (hB hej)
  have h2 := ((hsepB e).1.trans (hsepA e).2).trans (hA hej)
  rw [hei] at h1 h2
  exact ⟨lt_of_le_of_ne h1 (hne i j),lt_of_le_of_ne h2 (hne j i).symm⟩

theorem root_enum_eval_product {n : ℕ} (P : ℝ[X]) (a : ℝ)
    (A : Fin n→ℝ) (hA : Finset.univ.val.map A=(P-C a).roots)
    (hs : (P-C a).Splits) (hdeg : 0<P.natDegree) (x : ℝ) :
    P.eval x-a=P.leadingCoeff*∏ i,(x-A i) := by
  have h : P-C a=C (P-C a).leadingCoeff*((P-C a).roots.map (X-C ·)).prod := hs.eq_prod_roots
  have he := congrArg (fun p : ℝ[X]=>p.eval x) h
  rw [← hA] at he
  simp only [eval_sub,eval_C,eval_mul,eval_multiset_prod,Multiset.map_map,
    Function.comp_apply,eval_X] at he
  rw [Finset.prod_map_val,leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp hdeg))] at he
  exact he

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_two_interleaving
#print axioms Conjectures.Erdos.P931.root_enum_eval_product
