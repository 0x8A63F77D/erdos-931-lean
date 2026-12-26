module
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Algebra.Polynomial.Splits

/-! Equality in the real-root Rolle count. This isolates the
multiplicity issue of two distinct fibres of a real polynomial. -/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- For a split real polynomial, every repeated derivative root must
already be a root of the polynomial. -/
theorem repeated_derivative_root_of_split
    (P : ℝ[X]) (hP : P.Splits) (hdeg : 0<P.natDegree)
    (x : ℝ) (hx : 1<P.derivative.roots.count x) : x∈P.roots := by
  classical
  by_contra hnx
  let S := P.roots.toFinset
  let T := P.derivative.roots.toFinset \ S
  let w : ℝ→ℕ := fun a=>P.derivative.roots.count a
  have hxT : x∈T := Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)),fun h=>hnx (Multiset.mem_toFinset.mp h)⟩
  have hw (a : ℝ) (ha : a∈T) : 0<w a :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)
  have htw : T.card+1≤∑ a∈T,w a := by
    have h1 : (∑ a∈T,1) + 1≤∑ a∈T,(1+(w a-1)) := by
      rw [Finset.sum_add_distrib]
      apply Nat.add_le_add_left
      exact (show 1≤w x-1 by dsimp [w]; omega).trans (Finset.single_le_sum (f:=fun a=>w a-1) (fun _ _=>Nat.zero_le _) hxT)
    simpa only [Finset.sum_const,smul_eq_mul,mul_one,Nat.succ_eq_add_one] using h1.trans
      (Finset.sum_le_sum fun a ha=>by have := hw a ha; omega)
  have hs : ∑ a∈S,P.roots.count a=P.natDegree := by
    rw [Multiset.toFinset_sum_count_eq,hP.natDegree_eq_card_roots]
  have hr : S.card≤T.card+1 := P.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
  have hsw : P.natDegree≤(∑ a∈S,w a)+S.card := by
    rw [← hs,Finset.card_eq_sum_ones,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a ha
    have hc : 0<P.roots.count a := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
    have he := rootMultiplicity_sub_one_le_derivative_rootMultiplicity P a
    rw [← count_roots,← count_roots] at he
    change P.roots.count a≤P.derivative.roots.count a+1
    omega
  have hunion : (∑ a∈S,w a)+∑ a∈T,w a=P.derivative.roots.card := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    have he : S ∪ T=S ∪ P.derivative.roots.toFinset := by
      dsimp [T]
      ext a
      simp only [Finset.mem_union,Finset.mem_sdiff]
      tauto
    rw [he,← Multiset.toFinset_sum_count_eq]
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro a ha hna
    exact Multiset.count_eq_zero.mpr (fun h=>hna (Multiset.mem_toFinset.mpr h))
  have hdc : P.derivative.roots.card≤P.natDegree-1 :=
    (card_roots' _).trans (by rw [natDegree_derivative])
  omega

/-- Since two different levels have disjoint zero sets, the common
derivative of two fully real fibres has no repeated root. -/
theorem derivative_roots_nodup_of_two_split
    (P : ℝ[X]) (a b : ℝ) (hab : a≠b) (hdeg : 0<P.natDegree)
    (ha : (P-C a).Splits) (hb : (P-C b).Splits) : P.derivative.roots.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  by_contra! h
  have hae := repeated_derivative_root_of_split (P-C a) ha (by rwa [natDegree_sub_C]) x
    (by simpa only [derivative_sub,derivative_C,sub_zero] using h)
  have hbe := repeated_derivative_root_of_split (P-C b) hb (by rwa [natDegree_sub_C]) x
    (by simpa only [derivative_sub,derivative_C,sub_zero] using h)
  have hpa : P-C a≠0 := by
    intro h; have e := congrArg natDegree h; rw [natDegree_sub_C,natDegree_zero] at e; omega
  have hpb : P-C b≠0 := by
    intro h; have e := congrArg natDegree h; rw [natDegree_sub_C,natDegree_zero] at e; omega
  apply hab
  have ea : P.eval x=a := by simpa [IsRoot,sub_eq_zero] using (mem_roots hpa).mp hae
  have eb : P.eval x=b := by simpa [IsRoot,sub_eq_zero] using (mem_roots hpb).mp hbe
  exact ea.symm.trans eb

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.repeated_derivative_root_of_split
#print axioms Conjectures.Erdos.P931.derivative_roots_nodup_of_two_split
