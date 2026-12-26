module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleCounting

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
/-- A set covered by the roots of the finitely many nonzero scalar
differences has cardinality at most the number of ratios times degree. -/
theorem comparable_ratio_root_card (S R : Finset K) (QF QG : K[X])
    (hdeg : QF.natDegree=QG.natDegree)
    (hne : ∀ lam : K,QF-C lam*QG≠0)
    (hroot : ∀ a∈S,∃ lam∈R,QF.eval a=lam*QG.eval a) :
    S.card≤R.card*QF.natDegree := by
  let T (lam : K) := (QF-C lam*QG).roots.toFinset
  have hs : S⊆R.biUnion T := by
    intro a ha
    obtain ⟨lam,hlam,h⟩ := hroot a ha
    refine Finset.mem_biUnion.mpr ⟨lam,hlam,?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (hne lam)).mpr (by simp [IsRoot,h]))
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le_card_mul
  intro lam _
  have hd : (QF-C lam*QG).natDegree≤QF.natDegree :=
    (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans_eq hdeg.symm))
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd)

omit [IsAlgClosed K] in
/-- Equal local degrees together with a label ratio identify a root of
one cleared scalar difference, regardless of the actual multiplicity. -/
theorem comparable_balanced_ratio_root (I S : Finset K) (F G QF QG : K[X])
    (a lam : K) (ha : a∈S) (hi : F.eval a∈I) (hj : G.eval a∈I)
    (hF : 0<F.natDegree) (hG : 0<G.natDegree)
    (hbal : comparableMultiplicity F a=comparableMultiplicity G a)
    (hQF : comparableMarkPolynomial S*F.derivative=((comparableMarkPolynomial I).comp F)*QF)
    (hQG : comparableMarkPolynomial S*G.derivative=((comparableMarkPolynomial I).comp G)*QG)
    (hlam : (comparableMarkPolynomial I).derivative.eval (G.eval a)=
      lam*(comparableMarkPolynomial I).derivative.eval (F.eval a)) :
    QF.eval a=lam*QG.eval a := by
  have h := comparable_logDerivative_shared_ratio I S F G QF QG a ha hi hj hF hG hQF hQG
  rw [hbal,hlam] at h
  have hg0 : G-C (G.eval a)≠0 := by
    intro he
    have hd : (G-C (G.eval a)).natDegree=G.natDegree := natDegree_sub_C
    rw [he,natDegree_zero] at hd
    omega
  have hm : comparableMultiplicity G a≠0 :=
    ((rootMultiplicity_pos hg0).mpr (by simp [IsRoot])).ne'
  have he := comparableMarkPolynomial_derivative_ne_zero I (F.eval a) hi
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hm) he)
  linear_combination h

omit [IsAlgClosed K] in
/-- Upper bound on the actual double-simple points when the target
grid derivative values admit a finite ratio set. -/
theorem comparable_doubleSimple_upper (I R : Finset K) (F G QF QG : K[X])
    (hF : 0<F.natDegree) (hG : 0<G.natDegree) (hI : 0<I.card)
    (hshare : comparableMarks I G⊆comparableMarks I F)
    (hQF : comparableMarkPolynomial (comparableMarks I F)*F.derivative=((comparableMarkPolynomial I).comp F)*QF)
    (hQG : comparableMarkPolynomial (comparableMarks I F)*G.derivative=((comparableMarkPolynomial I).comp G)*QG)
    (hdeg : QF.natDegree=QG.natDegree)
    (hne : ∀ lam : K,QF-C lam*QG≠0)
    (hRatio : ∀ i∈I,∀ j∈I,∃ lam∈R,
      (comparableMarkPolynomial I).derivative.eval j=lam*(comparableMarkPolynomial I).derivative.eval i) :
    (comparableDoubleSimple (comparableMarks I G) F G).card≤R.card*QF.natDegree := by
  apply comparable_ratio_root_card _ _ QF QG hdeg hne
  intro a ha
  have hh := Finset.mem_filter.mp ha
  have haF := hshare hh.1
  have hi := (comparableMarks_mem_iff I F hF hI a).mp haF
  have hj := (comparableMarks_mem_iff I G hG hI a).mp hh.1
  obtain ⟨lam,hlam,hval⟩ := hRatio _ hi _ hj
  exact ⟨lam,hlam,comparable_balanced_ratio_root I _ F G QF QG a lam haF hi hj hF hG
    (hh.2.1.trans hh.2.2.symm) hQF hQG hval⟩

omit [IsAlgClosed K] in
/-- The derivative values of the actual three-label grid. Centering
would not alter the ratios, so use the original interval 0,1,2. -/
theorem comparable_threeGrid_derivative (v : K) (hv : v∈({0,1,2}:Finset K)) :
    (comparableMarkPolynomial ({0,1,2}:Finset K)).derivative.eval v∈({2,-1}:Finset K) := by
  have hpoly : comparableMarkPolynomial ({0,1,2}:Finset K) =
      (X-C (0:K))*((X-C (1:K))*(X-C (2:K))) := by
    unfold comparableMarkPolynomial
    rw [Finset.prod_insert (by norm_num),Finset.prod_insert (by norm_num),Finset.prod_singleton]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;>
    rw [hpoly] <;>
    norm_num [derivative_mul,derivative_X_sub_C,eval_mul,eval_add,eval_sub,eval_C,eval_X]

omit [IsAlgClosed K] in
theorem comparable_threeGrid_ratio (i j : K)
    (hi : i∈({0,1,2}:Finset K)) (hj : j∈({0,1,2}:Finset K)) :
    ∃ lam∈({1,-2,-(1/2)}:Finset K),
      (comparableMarkPolynomial ({0,1,2}:Finset K)).derivative.eval j=
        lam*(comparableMarkPolynomial ({0,1,2}:Finset K)).derivative.eval i := by
  have ha := comparable_threeGrid_derivative i hi
  have hb := comparable_threeGrid_derivative j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact ⟨1,by simp,by rw [ha,hb,one_mul]⟩
  · exact ⟨-(1/2),by simp,by rw [ha,hb]; ring⟩
  · exact ⟨-2,by simp,by rw [ha,hb]; ring⟩
  · exact ⟨1,by simp,by rw [ha,hb,one_mul]⟩

/-- Complete exclusion of the equal-degree three-label, one-extra
point single-pole branch, without conditions on leading coefficients. -/
theorem comparable_threeGrid_no_extra (F G : K[X]) (a : K)
    (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree)
    (ha : a∈comparableMarks ({0,1,2}:Finset K) F)
    (hshare : comparableMarks ({0,1,2}:Finset K) G=
      (comparableMarks ({0,1,2}:Finset K) F).erase a) : False := by
  let I : Finset K := {0,1,2}
  let R : Finset K := {1,-2,-(1/2)}
  have hI : I.card=3 := by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem (by norm_num),Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have hR : R.card≤3 := by
    dsimp only [R]
    calc
      _ ≤ ({(-2:K),-(1/2)} : Finset K).card+1 := Finset.card_insert_le _ _
      _ ≤ ({-(1/2:K)} : Finset K).card+1+1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by rw [Finset.card_singleton]
  obtain ⟨QF,QG,hQF,hQG,hdF,hdeg,hne⟩ :=
    comparable_logPair_exists I F G a hF heq (by omega) ha hshare
  have hl := comparable_doubleSimple_lower I F G a hF heq hI.ge ha hshare QF.natDegree hdF
  have hu := comparable_doubleSimple_upper I R F G QF QG hF (by omega) (by omega)
    (by rw [show comparableMarks I G=(comparableMarks I F).erase a from hshare]; exact Finset.erase_subset _ _)
    hQF hQG hdeg hne (fun i hi j hj=>comparable_threeGrid_ratio i j hi hj)
  have hp : F-C (F.eval a)≠0 := by
    intro h
    have hd : (F-C (F.eval a)).natDegree=F.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have hm : 0<comparableMultiplicity F a := (rootMultiplicity_pos hp).mpr (by simp [IsRoot])
  rw [hI] at hl
  simp only [Nat.sub_self,zero_mul,add_zero] at hl
  have hRm : R.card*QF.natDegree≤3*QF.natDegree := Nat.mul_le_mul_right _ hR
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_ratio_root_card
#print axioms Conjectures.Erdos.P931.comparable_balanced_ratio_root
#print axioms Conjectures.Erdos.P931.comparable_doubleSimple_upper
#print axioms Conjectures.Erdos.P931.comparable_threeGrid_derivative
#print axioms Conjectures.Erdos.P931.comparable_threeGrid_ratio
#print axioms Conjectures.Erdos.P931.comparable_threeGrid_no_extra
