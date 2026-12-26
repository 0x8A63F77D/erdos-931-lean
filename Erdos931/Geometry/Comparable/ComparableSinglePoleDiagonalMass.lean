module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleSmallCase

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] [DecidableEq K] in
/-- For a selected subset of the shared marks, the late mass is
bounded by the equal-local-degree count and the two ramification debts. -/
theorem comparable_mass_from_balanced (W : Finset K) (F G : K[X])
    (hF : ∀ a∈W,0<comparableMultiplicity F a) (hG : ∀ a∈W,0<comparableMultiplicity G a) :
    (∑ a∈W,comparableMultiplicity G a)≤
      (W.filter (fun a=>comparableMultiplicity F a=comparableMultiplicity G a)).card+
      2*(∑ a∈W,(comparableMultiplicity G a-1))+
      (∑ a∈W,(comparableMultiplicity F a-1)) := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have hf := hF a ha
  have hg := hG a ha
  split_ifs with h <;> omega

/-- A selected set whose balanced points have derivative ratios in R
has its entire late multiplicity mass controlled by the exact degree
and both actual ramification sums. This includes diagonal and reflected
diagonal sets, with no assumed abstract table of weights. -/
theorem comparable_selected_mass_upper (I R W : Finset K) (F G QF QG : K[X])
    (a : K) (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree) (hI : 0<I.card)
    (ha : a∈comparableMarks I F)
    (hshare : comparableMarks I G=(comparableMarks I F).erase a)
    (hW : W⊆comparableMarks I G)
    (hQF : comparableMarkPolynomial (comparableMarks I F)*F.derivative=((comparableMarkPolynomial I).comp F)*QF)
    (hQG : comparableMarkPolynomial (comparableMarks I F)*G.derivative=((comparableMarkPolynomial I).comp G)*QG)
    (hd : QF.natDegree+I.card*F.natDegree=(comparableMarks I F).card+(F.natDegree-1))
    (hdeg : QF.natDegree=QG.natDegree)
    (hne : ∀ lam : K,QF-C lam*QG≠0)
    (hRatio : ∀ b∈W, comparableMultiplicity F b=comparableMultiplicity G b →
      ∃ lam∈R,(comparableMarkPolynomial I).derivative.eval (G.eval b)=
        lam*(comparableMarkPolynomial I).derivative.eval (F.eval b)) :
    (∑ b∈W,comparableMultiplicity G b)+3*QF.natDegree+comparableMultiplicity F a ≤
      R.card*QF.natDegree+3*F.natDegree := by
  let S := comparableMarks I F
  let V := comparableMarks I G
  let B := W.filter (fun b=>comparableMultiplicity F b=comparableMultiplicity G b)
  change a∈S at ha
  change V=S.erase a at hshare
  change W⊆V at hW
  have hG : 0<G.natDegree := by omega
  have hVS : V⊆S := by rw [hshare]; exact Finset.erase_subset _ _
  have hbalcard : B.card≤R.card*QF.natDegree := by
    apply comparable_ratio_root_card B R QF QG hdeg hne
    intro b hb
    have hh := Finset.mem_filter.mp hb
    have hS := hVS (hW hh.1)
    have hi := (comparableMarks_mem_iff I F hF hI b).mp hS
    have hj := (comparableMarks_mem_iff I G hG hI b).mp (hW hh.1)
    obtain ⟨lam,hlam,hval⟩ := hRatio b hh.1 hh.2
    exact ⟨lam,hlam,comparable_balanced_ratio_root I S F G QF QG b lam hS hi hj hF hG hh.2 hQF hQG hval⟩
  have hpos (p : K[X]) (hp : 0<p.natDegree) (b : K) : 0<comparableMultiplicity p b := by
    have hn : p-C (p.eval b)≠0 := by
      intro h
      have hdeg : (p-C (p.eval b)).natDegree=p.natDegree := natDegree_sub_C
      rw [h,natDegree_zero] at hdeg
      omega
    exact (rootMultiplicity_pos hn).mpr (by simp [IsRoot])
  have hmass := comparable_mass_from_balanced W F G
    (fun b _=>hpos F hF b) (fun b _=>hpos G hG b)
  change (∑ b∈W,comparableMultiplicity G b)≤B.card+
    2*(∑ b∈W,(comparableMultiplicity G b-1))+
    (∑ b∈W,(comparableMultiplicity F b-1)) at hmass
  have hsubF : (∑ b∈W,(comparableMultiplicity F b-1))≤∑ b∈V,(comparableMultiplicity F b-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hW (fun _ _ _=>Nat.zero_le _)
  have hsubG : (∑ b∈W,(comparableMultiplicity G b-1))≤∑ b∈V,(comparableMultiplicity G b-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hW (fun _ _ _=>Nat.zero_le _)
  have hR1 := comparable_marked_ramification I F hF hI
  have hR2 := comparable_marked_ramification I G hG hI
  change (∑ b∈S,(comparableMultiplicity F b-1))+S.card=I.card*F.natDegree at hR1
  change (∑ b∈V,(comparableMultiplicity G b-1))+V.card=I.card*G.natDegree at hR2
  rw [← heq] at hR2
  have hdel : (∑ b∈V,(comparableMultiplicity F b-1))+(comparableMultiplicity F a-1)=
      ∑ b∈S,(comparableMultiplicity F b-1) := by
    rw [hshare,Finset.sum_erase_add _ _ ha]
  have hcard : V.card+1=S.card := by
    rw [hshare,Finset.card_erase_of_mem ha]
    have hh : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  change QF.natDegree+I.card*F.natDegree=S.card+(F.natDegree-1) at hd
  have haPos := hpos F hF a
  omega

/-- Actual diagonal mass, in raw late multiplicities. -/
@[expose] def comparableDiagonalMass (I : Finset K) (F G : K[X]) : ℕ :=
  ∑ b∈(comparableMarks I G).filter (fun b=>F.eval b=G.eval b),comparableMultiplicity G b

/-- The paper's diagonal upper bound, strictly below 3m because the
early exclusive point has positive degree. -/
theorem comparable_diagonal_mass_lt (I : Finset K) (F G : K[X]) (a : K)
    (hF : 0<F.natDegree) (heq : F.natDegree=G.natDegree) (hI : 0<I.card)
    (ha : a∈comparableMarks I F)
    (hshare : comparableMarks I G=(comparableMarks I F).erase a) :
    comparableDiagonalMass I F G<3*F.natDegree := by
  obtain ⟨QF,QG,hQF,hQG,hd,hdeg,hne⟩ := comparable_logPair_exists I F G a hF heq hI ha hshare
  let W := (comparableMarks I G).filter (fun b=>F.eval b=G.eval b)
  have h := comparable_selected_mass_upper I ({1}:Finset K) W F G QF QG a hF heq hI ha hshare
    (Finset.filter_subset _ _) hQF hQG hd hdeg hne (by
      intro b hb _
      exact ⟨1,by simp,by rw [(Finset.mem_filter.mp hb).2,one_mul]⟩)
  have hp : F-C (F.eval a)≠0 := by
    intro h
    have hd : (F-C (F.eval a)).natDegree=F.natDegree := natDegree_sub_C
    rw [h,natDegree_zero] at hd
    omega
  have haPos : 0<comparableMultiplicity F a := (rootMultiplicity_pos hp).mpr (by simp [IsRoot])
  change comparableDiagonalMass I F G+3*QF.natDegree+comparableMultiplicity F a≤_ at h
  simp only [Finset.card_singleton,one_mul] at h
  omega

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_mass_from_balanced
#print axioms Conjectures.Erdos.P931.comparable_selected_mass_upper
#print axioms Conjectures.Erdos.P931.comparable_diagonal_mass_lt
