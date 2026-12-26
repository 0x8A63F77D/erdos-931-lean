module
public import Conjectures.Erdos.P931.ParameterLine
public import Conjectures.Erdos.P931.LowerEndpointDiscriminantBudget

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- The monic product of distinct points in a finite set. -/
@[expose] def comparableMarkPolynomial (s : Finset K) : K[X] :=
    ∏ a∈s, (X-C a)

omit [DecidableEq K] in
theorem comparableMarkPolynomial_monic (s : Finset K) :
    (comparableMarkPolynomial s).Monic := by
  unfold comparableMarkPolynomial
  exact monic_prod_X_sub_C id s

omit [DecidableEq K] in
theorem comparableMarkPolynomial_degree (s : Finset K) :
    (comparableMarkPolynomial s).natDegree=s.card := by
  unfold comparableMarkPolynomial
  exact natDegree_finsetProd_X_sub_C_eq_card s id

theorem comparableMarkPolynomial_erase_mul (s : Finset K) (a : K) (ha : a∈s) :
    comparableMarkPolynomial s=(X-C a)*comparableMarkPolynomial (s.erase a) := by
  unfold comparableMarkPolynomial
  exact (Finset.mul_prod_erase s (fun x=>X-C x) ha).symm

omit [DecidableEq K] in
theorem comparableMarkPolynomial_eval_ne_zero (s : Finset K) (a : K) (ha : a∉s) :
    (comparableMarkPolynomial s).eval a≠0 := by
  unfold comparableMarkPolynomial
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
  exact fun h=>ha (h.symm ▸ hb)

theorem comparableMarkPolynomial_derivative_at_mark (s : Finset K) (a : K) (ha : a∈s) :
    (comparableMarkPolynomial s).derivative.eval a =
        (comparableMarkPolynomial (s.erase a)).eval a := by
  rw [comparableMarkPolynomial_erase_mul s a ha,derivative_mul,derivative_X_sub_C]
  simp

theorem comparableMarkPolynomial_derivative_ne_zero (s : Finset K) (a : K) (ha : a∈s) :
    (comparableMarkPolynomial s).derivative.eval a≠0 := by
  rw [comparableMarkPolynomial_derivative_at_mark s a ha]
  exact comparableMarkPolynomial_eval_ne_zero _ _ (Finset.notMem_erase a s)

theorem comparableMarkPolynomial_eval_zero_iff (s : Finset K) (a : K) :
    (comparableMarkPolynomial s).eval a=0 ↔ a∈s := by
  refine ⟨fun h=>by
    by_contra ha
    exact comparableMarkPolynomial_eval_ne_zero s a ha h,fun ha=>?_⟩
  rw [comparableMarkPolynomial_erase_mul s a ha]
  simp

/-- Actual multiplicity in the pullback of a squarefree target grid. -/
theorem comparableMarkPolynomial_comp_multiplicity (I : Finset K)
    (F : K[X]) (a : K) (ha : F.eval a∈I) (hF : 0<F.natDegree) :
    rootMultiplicity a ((comparableMarkPolynomial I).comp F)=
      rootMultiplicity a (F-C (F.eval a)) := by
  rw [comparableMarkPolynomial_erase_mul I _ ha,mul_comp,sub_comp,X_comp,C_comp]
  have h1 : F-C (F.eval a)≠0 := by
    intro h
    have hd : (F-C (F.eval a)).natDegree=F.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have he : ((comparableMarkPolynomial (I.erase (F.eval a))).comp F).eval a≠0 := by
    rw [eval_comp]
    exact comparableMarkPolynomial_eval_ne_zero _ _ (Finset.notMem_erase _ _)
  have h2 : (comparableMarkPolynomial (I.erase (F.eval a))).comp F≠0 := by
    intro h
    exact he (h ▸ eval_zero)
  rw [rootMultiplicity_mul (mul_ne_zero h1 h2),rootMultiplicity_eq_zero he,add_zero]

/-- The distinct marked source points of the target grid. -/
@[expose] def comparableMarks (I : Finset K) (F : K[X]) : Finset K :=
    ((comparableMarkPolynomial I).comp F).roots.toFinset

theorem comparableMarks_mem_iff (I : Finset K) (F : K[X]) (hF : 0<F.natDegree)
    (hI : 0<I.card) (a : K) :
    a∈comparableMarks I F ↔ F.eval a∈I := by
  have h0 : (comparableMarkPolynomial I).comp F≠0 := by
    intro h
    have hd := natDegree_comp (p:=comparableMarkPolynomial I) (q:=F)
    rw [h,natDegree_zero,comparableMarkPolynomial_degree] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hI hF)) hd.symm
  unfold comparableMarks
  rw [Multiset.mem_toFinset,mem_roots h0]
  change ((comparableMarkPolynomial I).comp F).eval a=0 ↔ _
  rw [eval_comp,comparableMarkPolynomial_eval_zero_iff]

variable [CharZero K] [IsAlgClosed K]

/-- Clearing the simple marked roots makes the logarithmic
differential polynomial. The degree is exact, not an upper bound. -/
theorem comparable_logDerivative_exists (I S : Finset K) (F : K[X])
    (hF : 0<F.natDegree) (hI : 0<I.card)
    (hS : comparableMarks I F ⊆ S) :
    ∃ Q : K[X], Q≠0 ∧
      (comparableMarkPolynomial S)*F.derivative=((comparableMarkPolynomial I).comp F)*Q ∧
      Q.natDegree+I.card*F.natDegree=S.card+(F.natDegree-1) := by
  let p := (comparableMarkPolynomial I).comp F
  let N := comparableMarkPolynomial S
  have hpdeg : p.natDegree=I.card*F.natDegree := by
    dsimp only [p]
    rw [natDegree_comp,comparableMarkPolynomial_degree]
  have hp : p≠0 := by
    intro h
    rw [h,natDegree_zero] at hpdeg
    exact (Nat.ne_of_gt (Nat.mul_pos hI hF)) hpdeg.symm
  have hN : N≠0 := (comparableMarkPolynomial_monic S).ne_zero
  have hFd : F.derivative≠0 := derivative_ne_zero.mpr (Nat.ne_of_gt hF)
  have hprod : N*F.derivative≠0 := mul_ne_zero hN hFd
  have hdvd : p∣N*F.derivative := by
    apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots,count_roots,rootMultiplicity_mul hprod]
    by_cases ha : a∈comparableMarks I F
    · have hi := (comparableMarks_mem_iff I F hF hI a).mp ha
      have hn : rootMultiplicity a p=rootMultiplicity a (F-C (F.eval a)) :=
        comparableMarkPolynomial_comp_multiplicity I F a hi hF
      have he := derivative_rootMultiplicity_of_root (p:=F-C (F.eval a)) (t:=a)
        (by simp [IsRoot])
      have hder : (F-C (F.eval a)).derivative=F.derivative := by simp
      rw [hder] at he
      have hm : rootMultiplicity a N=1 := by
        rw [← count_roots]
        dsimp only [N,comparableMarkPolynomial]
        rw [roots_prod_X_sub_C]
        exact Multiset.count_eq_one_of_mem S.nodup (hS ha)
      rw [hm,he,hn]
      omega
    · have ha' : a∉p.roots := by
        simpa only [comparableMarks,p,Multiset.mem_toFinset] using ha
      rw [← count_roots,Multiset.count_eq_zero.mpr ha']
      exact Nat.zero_le _
  obtain ⟨Q,hQ⟩ := hdvd
  have hQ0 : Q≠0 := by
    intro h
    rw [h,mul_zero] at hQ
    exact hprod hQ
  have hd := congrArg natDegree hQ
  rw [natDegree_mul hN hFd,natDegree_mul hp hQ0,hpdeg,natDegree_derivative,
    show N.natDegree=S.card from comparableMarkPolynomial_degree S] at hd
  exact ⟨Q,hQ0,hQ,by omega⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_monic
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_degree
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_erase_mul
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_eval_ne_zero
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_derivative_at_mark
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_derivative_ne_zero
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_eval_zero_iff
#print axioms Conjectures.Erdos.P931.comparableMarkPolynomial_comp_multiplicity
#print axioms Conjectures.Erdos.P931.comparableMarks_mem_iff
#print axioms Conjectures.Erdos.P931.comparable_logDerivative_exists
