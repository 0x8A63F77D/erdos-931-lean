module
public import Erdos931.Geometry.Projective.RationalMapRamification

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- In arbitrary characteristic, wild ramification can only increase
the local Wronskian multiplicity.  Separability is represented by the
nonvanishing actual Wronskian, rather than assumed tame. -/
theorem strictDisk_wronskian_root_loss {P Q : K[X]} (hw : wronskian P Q≠0) (a : K) :
    rootMultiplicity a P-1≤rootMultiplicity a (wronskian P Q) := by
  rw [le_rootMultiplicity_iff hw,wronskian]
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd P a)
  have h2 : (X-C a)^(rootMultiplicity a P-1)∣P :=
    (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd P a)
  exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

/-- Degree bound remains valid in positive characteristic, replacing
the equality for derivative degree by its universal upper bound. -/
theorem strictDisk_wronskian_degree (P Q : K[X]) (h : Q.natDegree<P.natDegree) :
    (wronskian P Q).natDegree≤P.natDegree+Q.natDegree-1 := by
  by_cases hq : Q.natDegree=0
  · rw [wronskian,derivative_of_natDegree_zero hq,mul_zero,sub_zero]
    exact natDegree_mul_le.trans (by have := natDegree_derivative_le P; omega)
  · have h1 := natDegree_mul_le (p:=P.derivative) (q:=Q)
    have h2 := natDegree_mul_le (p:=P) (q:=Q.derivative)
    have h3 := natDegree_derivative_le P
    have h4 := natDegree_derivative_le Q
    unfold wronskian
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

namespace InfinityPoleMap
variable (F : InfinityPoleMap K)

theorem strictDisk_fiber_loss (hw : F.W≠0) (c a : K) :
    rootMultiplicity a (F.fiberPoly c)-1≤rootMultiplicity a F.W := by
  have hh : wronskian (F.fiberPoly c) F.map.denom=F.W := wronskian_shift _ _ _
  have hj := strictDisk_wronskian_root_loss (hh ▸ hw) a
  rwa [hh] at hj

theorem strictDisk_pole_loss (hw : F.W≠0) (a : K) :
    rootMultiplicity a F.map.denom-1≤rootMultiplicity a F.W := by
  have hh : wronskian F.map.denom F.map.num= -F.W := wronskian_swap _ _
  have hj := strictDisk_wronskian_root_loss (hh ▸ neg_ne_zero.mpr hw) a
  classical
  have he : rootMultiplicity a (-F.W)=rootMultiplicity a F.W := by
    rw [←count_roots,roots_neg,count_roots]
  rwa [hh,he] at hj

variable [DecidableEq K] [IsAlgClosed K]

theorem strictDisk_fiber_count_le (hw : F.W≠0) (c : K) :
    F.M≤(∑ a∈F.fiberSet c,rootMultiplicity a F.W)+(F.fiberSet c).card := by
  rw [←F.fiber_count c,Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have h := F.strictDisk_fiber_loss hw c a
  omega

theorem strictDisk_pole_count_le (hw : F.W≠0) :
    F.Q≤(∑ a∈F.poles,rootMultiplicity a F.W)+F.poles.card := by
  change F.map.denom.natDegree≤_
  rw [←rootMultiplicity_sum F.map.denom F.poles
    (fun _ ha=>Multiset.mem_toFinset.mpr ha),Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  have h := F.strictDisk_pole_loss hw a
  omega

/-- This is genuine finite-direction ramification, in any
characteristic: the number of labels counts distinct residue values. -/
theorem strictDisk_marks_count_le (hw : F.W≠0) (S : Finset K) :
    S.card*F.M≤(∑ a∈F.marks S,rootMultiplicity a F.W)+(F.marks S).card := by
  rw [marks,Finset.sum_biUnion (F.pairwise_fibers S),Finset.card_biUnion (F.pairwise_fibers S),
    ←Finset.sum_add_distrib]
  rw [←Finset.sum_const_nat (s:=S) (f:=fun _=>F.M) (fun _ _=>rfl)]
  apply Finset.sum_le_sum
  intro c hc
  exact F.strictDisk_fiber_count_le hw c

theorem strictDisk_budget (hw : F.W≠0) (S : Finset K) :
    (∑ a∈F.marks S,rootMultiplicity a F.W)+2≤F.M+F.b := by
  have hp := F.strictDisk_pole_count_le hw
  let U := F.marks S ∪ F.poles
  let V := U ∪ F.W.roots.toFinset
  have hs : ∑ a∈V,rootMultiplicity a F.W=F.W.natDegree :=
    rootMultiplicity_sum F.W V (fun a ha=>Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ha))
  have hb : (∑ a∈U,rootMultiplicity a F.W)≤F.W.natDegree := by
    rw [←hs]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intro a _ _
    exact Nat.zero_le _
  have hu : (∑ a∈U,rootMultiplicity a F.W)=
      (∑ a∈F.marks S,rootMultiplicity a F.W)+∑ a∈F.poles,rootMultiplicity a F.W :=
    Finset.sum_union (F.marks_disjoint_poles S)
  rw [hu] at hb
  have hW := strictDisk_wronskian_degree F.map.num F.map.denom F.degree_lt
  change F.W.natDegree≤F.M+F.Q-1 at hW
  unfold b
  have hpos := F.M_pos
  omega

/-- Eligible directions: remove all specified actual-pole directions.
The chosen coordinate already puts one reduced pole at infinity. -/
def strictDiskDirections (S E : Finset K) : Finset K := F.marks S \ E

/-- Remove additionally all roots of the genuine reduced Wronskian. -/
def strictDiskSimpleDirections (S E : Finset K) : Finset K :=
  F.strictDiskDirections S E \ F.W.roots.toFinset

theorem strictDisk_direction_card (hw : F.W≠0) (S E : Finset K)
    (b : ℕ) (hE : E.card+F.b≤b) (ht : 1≤S.card) :
    (S.card-1)*F.M+2≤(F.strictDiskDirections S E).card+b := by
  have hm := F.strictDisk_marks_count_le hw S
  have hb := F.strictDisk_budget hw S
  have he := Finset.card_sdiff_add_card_inter (F.marks S) E
  have hi : ((F.marks S)∩E).card≤E.card := Finset.card_le_card Finset.inter_subset_right
  have hp : S.card*F.M=(S.card-1)*F.M+F.M := by
    calc
      _ = (S.card-1+1)*F.M := by rw [Nat.sub_add_cancel ht]
      _ = _ := by rw [Nat.add_mul,one_mul]
  unfold strictDiskDirections
  omega

omit [IsAlgClosed K] in
/-- In separable reduction every retained direction is a genuinely
simple preimage for its marked value (including wild characteristic). -/
theorem strictDisk_simpleDirection_isSimple (hw : F.W≠0) (S E : Finset K)
    (a : K) (ha : a∈F.strictDiskSimpleDirections S E) :
    ∃ c∈S,rootMultiplicity a (F.fiberPoly c)=1 := by
  obtain ⟨haM,haW⟩ := Finset.mem_sdiff.mp ha
  have ham := (Finset.mem_sdiff.mp haM).1
  obtain ⟨c,hc,hac⟩ := Finset.mem_biUnion.mp ham
  refine ⟨c,hc,?_⟩
  have hr := F.strictDisk_fiber_loss hw c a
  have hz : rootMultiplicity a F.W=0 := by
    rw [←count_roots,Multiset.count_eq_zero]
    simpa using haW
  have hpos : 0<rootMultiplicity a (F.fiberPoly c) :=
    (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
      ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp hac))
  omega

/-- The precise simple-direction bound of the disk argument.  No
tameness or equality of ramification losses is used. -/
theorem strictDisk_simpleDirection_card (hw : F.W≠0) (S E : Finset K)
    (b : ℕ) (hE : E.card+F.b≤b) (ht : 2≤S.card) :
    (S.card-2)*F.M+4≤(F.strictDiskSimpleDirections S E).card+2*b := by
  have hd := F.strictDisk_direction_card hw S E b hE (by omega)
  have hb := F.strictDisk_budget hw S
  let A := F.strictDiskDirections S E ∩ F.W.roots.toFinset
  have ha : A.card≤∑ a∈F.marks S,rootMultiplicity a F.W := by
    rw [Finset.card_eq_sum_ones]
    have h1 : (∑ a∈A,1)≤∑ a∈A,rootMultiplicity a F.W := by
      apply Finset.sum_le_sum
      intro a ha
      have hr := Multiset.mem_toFinset.mp (Finset.mem_inter.mp ha).2
      exact Nat.succ_le_of_lt ((rootMultiplicity_pos hw).mpr ((mem_roots hw).mp hr))
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show A⊆F.marks S from fun a ha=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1)
      (fun _ _ _=>Nat.zero_le _))
  have hA := Finset.card_sdiff_add_card_inter (F.strictDiskDirections S E) F.W.roots.toFinset
  change (F.strictDiskSimpleDirections S E).card+A.card=(F.strictDiskDirections S E).card at hA
  have hp : (S.card-1)*F.M=(S.card-2)*F.M+F.M := by
    calc
      _ = (S.card-2+1)*F.M := by rw [show S.card-2+1=S.card-1 by omega]
      _ = _ := by rw [Nat.add_mul,one_mul]
  omega

end InfinityPoleMap
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_wronskian_root_loss
#print axioms Conjectures.Erdos.P931.strictDisk_wronskian_degree
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_fiber_loss
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_pole_loss
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_fiber_count_le
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_pole_count_le
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_marks_count_le
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_budget
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_direction_card
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_simpleDirection_isSimple
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.strictDisk_simpleDirection_card
