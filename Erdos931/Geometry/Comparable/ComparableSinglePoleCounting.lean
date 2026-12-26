module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleResidues

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
/-- All actual ramification charges across the marked fibres, counted
as local degree minus one at each distinct marked point. -/
theorem comparable_marked_ramification (I : Finset K) (F : K[X])
    (hF : 0<F.natDegree) (hI : 0<I.card) :
    (∑ a∈comparableMarks I F, (comparableMultiplicity F a-1))+
      (comparableMarks I F).card=I.card*F.natDegree := by
  let p := (comparableMarkPolynomial I).comp F
  let S := comparableMarks I F
  have hd : p.natDegree=I.card*F.natDegree := by
    dsimp only [p]
    rw [natDegree_comp,comparableMarkPolynomial_degree]
  have hp : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hI hF)) hd.symm
  have hm (a : K) (ha : a∈S) :
      comparableMultiplicity F a=rootMultiplicity a p := by
    exact (comparableMarkPolynomial_comp_multiplicity I F a
      ((comparableMarks_mem_iff I F hF hI a).mp ha) hF).symm
  have hpos (a : K) (ha : a∈S) : 0<comparableMultiplicity F a := by
    rw [hm a ha]
    exact (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha))
  have hs : (∑ a∈S,comparableMultiplicity F a)=I.card*F.natDegree := by
    calc
      _ = ∑ a∈S,rootMultiplicity a p := Finset.sum_congr rfl hm
      _ = p.roots.card := by
        simp only [← count_roots]
        exact Multiset.toFinset_sum_count_eq p.roots
      _ = _ := by rw [IsAlgClosed.card_roots_eq_natDegree,hd]
  change (∑ a∈S,(comparableMultiplicity F a-1))+S.card=_
  rw [← hs,Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h := hpos a ha
  omega

/-- The actual double-simple shared marks. -/
@[expose] def comparableDoubleSimple (S : Finset K) (F G : K[X]) : Finset K :=
  S.filter (fun a=>comparableMultiplicity F a=1 ∧ comparableMultiplicity G a=1)

omit [CharZero K] [IsAlgClosed K] [DecidableEq K] in
theorem comparable_doubleSimple_card (S : Finset K) (F G : K[X])
    (hF : ∀ a∈S,0<comparableMultiplicity F a)
    (hG : ∀ a∈S,0<comparableMultiplicity G a) :
    S.card ≤ (comparableDoubleSimple S F G).card+
      (∑ a∈S, (comparableMultiplicity F a-1))+
      ∑ a∈S, (comparableMultiplicity G a-1) := by
  rw [Finset.card_eq_sum_ones S]
  change (∑ a∈S,(1:ℕ)) ≤ _
  rw [comparableDoubleSimple,Finset.card_eq_sum_ones,Finset.sum_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have hf := hF a ha
  have hg := hG a ha
  split_ifs with h <;> omega

omit [CharZero K] in
/-- For two equal-degree polynomial maps with one exclusive early point,
the actual double-simple count is at least 3d+(k−3)m+e. -/
theorem comparable_doubleSimple_lower (I : Finset K) (F G : K[X])
    (a : K) (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree)
    (hI : 3≤I.card) (ha : a∈comparableMarks I F)
    (hshare : comparableMarks I G=(comparableMarks I F).erase a)
    (d : ℕ) (hd : d+I.card*F.natDegree=(comparableMarks I F).card+(F.natDegree-1)) :
    3*d+(I.card-3)*F.natDegree+comparableMultiplicity F a ≤
      (comparableDoubleSimple (comparableMarks I G) F G).card := by
  let S := comparableMarks I F
  let V := comparableMarks I G
  change a∈S at ha
  change V=S.erase a at hshare
  have hG : 0<G.natDegree := by omega
  have hA : a∉V := by rw [hshare]; exact Finset.notMem_erase _ _
  have hVS : V⊆S := by rw [hshare]; exact Finset.erase_subset _ _
  have hpos (p : K[X]) (hp : 0<p.natDegree) (b : K) : 0<comparableMultiplicity p b := by
    have hn : p-C (p.eval b)≠0 := by
      intro h
      have hdeg : (p-C (p.eval b)).natDegree=p.natDegree := natDegree_sub_C
      rw [h,natDegree_zero] at hdeg
      omega
    exact (rootMultiplicity_pos hn).mpr (by simp [IsRoot])
  have hcount := comparable_doubleSimple_card V F G
    (fun b _=>hpos F hF b) (fun b _=>hpos G hG b)
  have hR1 := comparable_marked_ramification I F hF (by omega)
  have hR2 := comparable_marked_ramification I G hG (by omega)
  have hdel : (∑ b∈V,(comparableMultiplicity F b-1))+(comparableMultiplicity F a-1)=
      ∑ b∈S,(comparableMultiplicity F b-1) := by
    rw [hshare,Finset.sum_erase_add _ _ ha]
  have hcard : V.card+1=S.card := by
    rw [hshare,Finset.card_erase_of_mem ha]
    have hh : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hkm : I.card*F.natDegree=(I.card-3)*F.natDegree+3*F.natDegree := by
    conv_lhs => rw [show I.card=I.card-3+3 by omega,Nat.add_mul]
  have haPos := hpos F hF a
  change (∑ b∈S,(comparableMultiplicity F b-1))+S.card=I.card*F.natDegree at hR1
  change (∑ b∈V,(comparableMultiplicity G b-1))+V.card=I.card*G.natDegree at hR2
  rw [← heq] at hR2
  change d+I.card*F.natDegree=S.card+(F.natDegree-1) at hd
  change 3*d+(I.card-3)*F.natDegree+comparableMultiplicity F a ≤ (comparableDoubleSimple V F G).card 
  omega

/-- The two cleared actual polynomials have equal degree and none of
their scalar linear combinations QF−λQG can vanish identically. -/
theorem comparable_logPair_exists (I : Finset K) (F G : K[X]) (a : K)
    (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree) (hI : 0<I.card)
    (ha : a∈comparableMarks I F)
    (hshare : comparableMarks I G=(comparableMarks I F).erase a) :
    ∃ QF QG : K[X],
      comparableMarkPolynomial (comparableMarks I F)*F.derivative=((comparableMarkPolynomial I).comp F)*QF ∧
      comparableMarkPolynomial (comparableMarks I F)*G.derivative=((comparableMarkPolynomial I).comp G)*QG ∧
      QF.natDegree+I.card*F.natDegree=(comparableMarks I F).card+(F.natDegree-1) ∧
      QF.natDegree=QG.natDegree ∧
      ∀ lam : K, QF-C lam*QG≠0 := by
  let S := comparableMarks I F
  have hG : 0<G.natDegree := by omega
  have hS : comparableMarks I G⊆S := by rw [hshare]; exact Finset.erase_subset _ _
  obtain ⟨QF,_,hQF,hdF⟩ := comparable_logDerivative_exists I S F hF hI (Finset.Subset.refl _)
  obtain ⟨QG,_,hQG,hdG⟩ := comparable_logDerivative_exists I S G hG hI hS
  have hfa := (comparableMarks_mem_iff I F hF hI a).mp ha
  have hga : G.eval a∉I := by
    intro h
    have hm := (comparableMarks_mem_iff I G hG hI a).mpr h
    rw [hshare] at hm
    exact Finset.notMem_erase _ _ hm
  have hQFne := comparable_logDerivative_ne_zero_at_mark I S F QF a ha hfa hF hQF
  have hQGzero := comparable_logDerivative_zero_at_exclusive I S G QG a ha hga hQG
  refine ⟨QF,QG,hQF,hQG,hdF,?_,?_⟩
  · rw [← heq] at hdG
    omega
  · intro lam h
    have hp := congrArg (Polynomial.eval a) h
    exact hQFne (by simpa [eval_sub,eval_mul,eval_C,hQGzero] using hp) 
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_marked_ramification
#print axioms Conjectures.Erdos.P931.comparable_doubleSimple_card
#print axioms Conjectures.Erdos.P931.comparable_doubleSimple_lower
#print axioms Conjectures.Erdos.P931.comparable_logPair_exists
