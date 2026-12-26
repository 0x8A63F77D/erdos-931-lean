module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleDiagonalMass

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem comparable_fourGrid_polynomial :
    comparableMarkPolynomial ({0,1,2,3}:Finset K) =
      (X-C (0:K))*((X-C (1:K))*((X-C (2:K))*(X-C (3:K)))) := by
  unfold comparableMarkPolynomial
  rw [Finset.prod_insert (by norm_num),Finset.prod_insert (by norm_num),
    Finset.prod_insert (by norm_num),Finset.prod_singleton]

omit [IsAlgClosed K] in
theorem comparable_fourGrid_derivative (v : K) (hv : v∈({0,1,2,3}:Finset K)) :
    (comparableMarkPolynomial ({0,1,2,3}:Finset K)).derivative.eval v∈({-6,2,-2,6}:Finset K) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;>
    rw [comparable_fourGrid_polynomial] <;>
    norm_num [derivative_mul,derivative_X_sub_C,eval_mul,eval_add,eval_sub,eval_C,eval_X]

omit [IsAlgClosed K] in
theorem comparable_fourGrid_ratio (i j : K)
    (hi : i∈({0,1,2,3}:Finset K)) (hj : j∈({0,1,2,3}:Finset K)) :
    ∃ lam∈({1,-1,3,-3,1/3,-(1/3)}:Finset K),
      (comparableMarkPolynomial ({0,1,2,3}:Finset K)).derivative.eval j=
        lam*(comparableMarkPolynomial ({0,1,2,3}:Finset K)).derivative.eval i := by
  have ha := comparable_fourGrid_derivative i hi
  have hb := comparable_fourGrid_derivative j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb
  · exact ⟨1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-(1/3), by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨1/3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-1, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨1/3, by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨-(1/3), by simp, by rw [ha,hb]; norm_num⟩
  · exact ⟨1, by simp, by rw [ha,hb]; norm_num⟩

omit [IsAlgClosed K] in
theorem comparable_fourGrid_reflection_derivative (v : K) (hv : v∈({0,1,2,3}:Finset K)) :
    (comparableMarkPolynomial ({0,1,2,3}:Finset K)).derivative.eval (3-v)=
      -(comparableMarkPolynomial ({0,1,2,3}:Finset K)).derivative.eval v := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;>
    rw [comparable_fourGrid_polynomial] <;>
    norm_num [derivative_mul,derivative_X_sub_C,eval_mul,eval_add,eval_sub,eval_C,eval_X]

/-- The reflected diagonal mass on the actual uncentered four-label grid. -/
@[expose] def comparableFourReflectedMass (F G : K[X]) : ℕ :=
  ∑ b∈(comparableMarks ({0,1,2,3}:Finset K) G).filter (fun b=>F.eval b+G.eval b=3),
    comparableMultiplicity G b

/-- The diagonal and its reflected diagonal of the four-label grid
are disjoint, so their masses really add. The derivative-ratio bound
with two ratios and the double-simple six-ratio lower count together
give the exact strict 8m/3 bound of the paper. -/
theorem comparable_fourGrid_mass_bound (F G : K[X]) (a : K)
    (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree)
    (ha : a∈comparableMarks ({0,1,2,3}:Finset K) F)
    (hshare : comparableMarks ({0,1,2,3}:Finset K) G=
      (comparableMarks ({0,1,2,3}:Finset K) F).erase a) :
    3*(comparableDiagonalMass ({0,1,2,3}:Finset K) F G+comparableFourReflectedMass F G)<
      8*F.natDegree := by
  let I : Finset K := {0,1,2,3}
  let R : Finset K := {1,-1,3,-3,1/3,-(1/3)}
  let W := (comparableMarks I G).filter (fun b=>F.eval b=G.eval b ∨ F.eval b+G.eval b=3)
  let A := (comparableMarks I G).filter (fun b=>F.eval b=G.eval b)
  let B := (comparableMarks I G).filter (fun b=>F.eval b+G.eval b=3)
  have hI : I.card=4 := by
    dsimp only [I]
    rw [Finset.card_insert_of_notMem (by norm_num),Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),Finset.card_singleton]
  have hR : R.card≤6 := by
    dsimp only [R]
    calc
      _ ≤ ({(-1:K),3,-3,1/3,-(1/3)} : Finset K).card+1 := Finset.card_insert_le _ _
      _ ≤ ({(3:K),-3,1/3,-(1/3)} : Finset K).card+1+1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({(-3:K),1/3,-(1/3)} : Finset K).card+1+1+1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({(1/3:K),-(1/3)} : Finset K).card+1+1+1+1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({-(1/3:K)} : Finset K).card+1+1+1+1+1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 6 := by rw [Finset.card_singleton]
  obtain ⟨QF,QG,hQF,hQG,hd,hdeg,hne⟩ :=
    comparable_logPair_exists I F G a hF heq (by omega) ha hshare
  have hl := comparable_doubleSimple_lower I F G a hF heq (by omega) ha hshare QF.natDegree hd
  have hu := comparable_doubleSimple_upper I R F G QF QG hF (by omega) (by omega)
    (by rw [show comparableMarks I G=(comparableMarks I F).erase a from hshare]; exact Finset.erase_subset _ _)
    hQF hQG hdeg hne (fun i hi j hj=>comparable_fourGrid_ratio i j hi hj)
  rw [hI] at hl
  norm_num at hl
  have hRm : R.card*QF.natDegree≤6*QF.natDegree := Nat.mul_le_mul_right _ hR
  have hlarge : F.natDegree+comparableMultiplicity F a≤3*QF.natDegree := by omega
  have hmass := comparable_selected_mass_upper I ({1,-1}:Finset K) W F G QF QG a hF heq
    (by omega) ha hshare (Finset.filter_subset _ _) hQF hQG hd hdeg hne (by
      intro b hb _
      have hh := Finset.mem_filter.mp hb
      rcases hh.2 with hdia|href
      · exact ⟨1,by simp,by rw [hdia,one_mul]⟩
      · have hS : comparableMarks I G⊆comparableMarks I F := by rw [show comparableMarks I G=(comparableMarks I F).erase a from hshare]; exact Finset.erase_subset _ _
        have hi := (comparableMarks_mem_iff I F hF (by omega) b).mp (hS hh.1)
        have hrefl : G.eval b=3-F.eval b := by linear_combination href
        refine ⟨-1,by simp,?_⟩
        rw [hrefl,neg_one_mul]
        exact comparable_fourGrid_reflection_derivative (F.eval b) hi)
  have h2 : ({1,-1}:Finset K).card=2 := by rw [Finset.card_insert_of_notMem (by norm_num),Finset.card_singleton]
  rw [h2] at hmass
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hb hc
    have hA := Finset.mem_filter.mp hb
    have hB := Finset.mem_filter.mp hc
    have hj := (comparableMarks_mem_iff I G (by omega) (by omega) b).mp hA.1
    change G.eval b∈({0,1,2,3}:Finset K) at hj
    rw [hA.2] at hB
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with hj|hj|hj|hj <;> rw [hj] at hB <;> norm_num at hB
  have heqW : W=A∪B := by
    ext b
    simp only [W,A,B,Finset.mem_filter,Finset.mem_union]
    tauto
  have heqMass : (∑ b∈W,comparableMultiplicity G b)=
      comparableDiagonalMass I F G+comparableFourReflectedMass F G := by
    rw [heqW,Finset.sum_union hdis]
    rfl
  rw [heqMass] at hmass
  have hp : F-C (F.eval a)≠0 := by
    intro h
    have hd : (F-C (F.eval a)).natDegree=F.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have haPos : 0<comparableMultiplicity F a := (rootMultiplicity_pos hp).mpr (by simp [IsRoot])
  change 3*(comparableDiagonalMass I F G+comparableFourReflectedMass F G)<8*F.natDegree
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_polynomial
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_derivative
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_ratio
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_reflection_derivative
#print axioms Conjectures.Erdos.P931.comparable_fourGrid_mass_bound
