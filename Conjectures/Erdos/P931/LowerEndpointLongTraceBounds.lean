module
public import Conjectures.Erdos.P931.LowerEndpointShortClosure

/-!
# Actual trace mass and exterior-node bound for the long lower endpoint

The actual rational trace, not an arbitrary nonnegative sequence,
has each row weight B_i^2/e. The exact loss identity includes the
exclusive early root. We derive the three bounds called
eq:lower-tbounds in the manuscript, after genuine polynomial
symmetrization. The endpoint estimate uses the paper's elementary
integer inequality 1-1/e ≤ (e-1)/2, equivalently 3 ≤ e+2/e,
to charge the two outer rows.

This is the arithmetic input for the orthogonal projection (L1).
The projection itself and its binomial/exponential bound are not
asserted here.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def endpointRowCount (F G : RatFunc K) (q j : ℕ) : ℕ :=
  ∑ i : Fin q,(endpointSharedCell F G j i.val).card

def endpointRowMultiplicity (F G : RatFunc K) (q j : ℕ) : ℕ :=
  ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,endpointMultiplicity F j a

def endpointRowDeficit (F G : RatFunc K) (q j : ℕ) : ℕ :=
  (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,(endpointMultiplicity F j a-1))+
    (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)

def endpointRowWeight (F G : RatFunc K) (q j : ℕ) : ℚ :=
  ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
    lateWeight q i.val/(endpointMultiplicity F j a:ℚ)

/- Exact account in each row: distinct shared points plus lost
multiplicities (including the exclusive root) equals M. -/
omit [CharZero K] in
theorem endpointRow_count_deficit {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (j : ℕ) :
    endpointRowCount F G q j+endpointRowDeficit F G q j=F.num.natDegree := by
  have hsplit : endpointRowCount F G q j+
      (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,(endpointMultiplicity F j a-1))=
        endpointRowMultiplicity F G q j := by
    unfold endpointRowCount endpointRowMultiplicity
    simp only [Finset.card_eq_sum_ones]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have h := d.multiplicity_pos j i.val a ha
    omega
  have hrow := d.row_budget j
  change endpointRowMultiplicity F G q j+
    (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree at hrow
  unfold endpointRowDeficit
  omega

omit [CharZero K] in
theorem endpointRow_total_deficit {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) :
    ∑ j∈Finset.range (L+1),endpointRowDeficit F G q j=F.num.natDegree := by
  simpa only [endpointRowDeficit,Finset.sum_add_distrib,
    endpointSharedSum,endpointExclusiveMultiplicity] using d.loss_exact

/- The two outer rows have at least M shared points in total. -/
omit [CharZero K] in
theorem endpointOuter_count {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hL : 0<L) :
    F.num.natDegree≤endpointRowCount F G q 0+endpointRowCount F G q L := by
  have hsub : ({0,L}:Finset ℕ)⊆Finset.range (L+1) := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> exact Finset.mem_range.mpr (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => (Nat.zero_le (endpointRowDeficit F G q j)))
  rw [Finset.sum_pair (Nat.ne_of_lt hL),endpointRow_total_deficit d] at h
  have h₀ := endpointRow_count_deficit d 0
  have h₁ := endpointRow_count_deficit d L
  omega

/- True weighted row mass: positive reciprocal multiplicities make
it nonnegative, bounded by the central binomial square times M. -/
omit [CharZero K] in
theorem endpointRow_weight_bounds {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (j : ℕ) :
    0≤endpointRowWeight F G q j ∧
      endpointRowWeight F G q j≤(F.num.natDegree:ℚ)*centralWeight q := by
  have hM : endpointRowMultiplicity F G q j≤F.num.natDegree := by
    have h := d.row_budget j
    change endpointRowMultiplicity F G q j+
      (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree at h
    omega
  have hB : 0≤centralWeight q := by
    have h := (lateWeight_bounds hq (show 0<q from hq)).2
    exact (show (0:ℚ)≤lateWeight q 0 from le_trans zero_le_one
      (lateWeight_bounds hq (show 0<q from hq)).1).trans h
  constructor
  · unfold endpointRowWeight
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro a ha
    exact div_nonneg ((show (0:ℚ)≤1 by decide).trans (lateWeight_bounds hq i.isLt).1)
      (by positivity)
  · have hpoint (i : Fin q) (a : K) (ha : a∈endpointSharedCell F G j i.val) :
        lateWeight q i.val/(endpointMultiplicity F j a:ℚ)≤
          centralWeight q*(endpointMultiplicity F j a:ℚ) := by
      have he := d.multiplicity_pos j i.val a ha
      have he' : (0:ℚ)<(endpointMultiplicity F j a:ℚ) := by exact_mod_cast he
      have he₁ : (1:ℚ)≤(endpointMultiplicity F j a:ℚ) := by exact_mod_cast Nat.succ_le_of_lt he
      have hw := lateWeight_bounds hq i.isLt
      have hw₀ : 0≤lateWeight q i.val := (show (0:ℚ)≤1 by decide).trans hw.1
      calc
        _ ≤ lateWeight q i.val := (div_le_iff₀ he').mpr
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he₁ hw₀)
        _ ≤ centralWeight q := hw.2
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he₁ hB
    calc
      _ ≤ ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
          centralWeight q*(endpointMultiplicity F j a:ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun a ha=>hpoint i a ha)
      _ = centralWeight q*(endpointRowMultiplicity F G q j:ℚ) := by
        simp only [endpointRowMultiplicity,Nat.cast_sum,Finset.mul_sum]
      _ ≤ centralWeight q*(F.num.natDegree:ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hB
      _ = _ := mul_comm _ _

/- Pointwise 3 ≤ e+2 B_i²/e follows from e=1, e=2, or e≥3;
this is the same integer loss inequality used in the manuscript. -/
theorem endpointReciprocal_bound (e : ℕ) (he : 0<e) (B : ℚ) (hB : 1≤B) :
    (3:ℚ)≤(e:ℚ)+2*B/(e:ℚ) := by
  rcases (show e=1 ∨ e=2 ∨ 3≤e by omega) with rfl|rfl|hh
  · norm_num
    linarith
  · norm_num
    linarith
  · have hh' : (3:ℚ)≤(e:ℚ) := by exact_mod_cast hh
    have hnon : 0≤2*B/(e:ℚ) := by positivity
    linarith

/- Summing the same pointwise loss bound over a true row. -/
omit [CharZero K] in
theorem endpointRow_reciprocal_lower {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (j : ℕ) :
    (3:ℚ)*(endpointRowCount F G q j:ℚ)≤
      (endpointRowMultiplicity F G q j:ℚ)+2*endpointRowWeight F G q j := by
  have hconst : (3:ℚ)*(endpointRowCount F G q j:ℚ)=
      ∑ i : Fin q,∑ _a∈endpointSharedCell F G j i.val,(3:ℚ) := by
    simp only [endpointRowCount,Nat.cast_sum,Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hconst]
  calc
    _ ≤ ∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
        ((endpointMultiplicity F j a:ℚ)+2*lateWeight q i.val/(endpointMultiplicity F j a:ℚ)) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun a ha=>endpointReciprocal_bound _
        (d.multiplicity_pos j i.val a ha) _ (lateWeight_bounds hq i.isLt).1)
    _ = _ := by
      simp only [endpointRowMultiplicity,endpointRowWeight,Nat.cast_sum,
        Finset.sum_add_distrib,Finset.mul_sum,mul_div_assoc]

/- The exterior row weights together consume at least M/2 by the
actual shared-point count and the total early multiplicity budget. -/
omit [CharZero K] in
theorem endpointOuter_weight {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hL : 0<L) :
    (F.num.natDegree:ℚ)/2≤endpointRowWeight F G q 0+endpointRowWeight F G q L := by
  have hcount := endpointOuter_count d hL
  have hcount' : (F.num.natDegree:ℚ)≤(endpointRowCount F G q 0:ℚ)+
      (endpointRowCount F G q L:ℚ) := by exact_mod_cast hcount
  have hm (j : ℕ) : (endpointRowMultiplicity F G q j:ℚ)≤(F.num.natDegree:ℚ) := by
    have h := d.row_budget j
    change endpointRowMultiplicity F G q j+
      (∑ a∈endpointExclusiveCell F G q j,endpointMultiplicity F j a)=F.num.natDegree at h
    exact_mod_cast (show endpointRowMultiplicity F G q j≤F.num.natDegree by omega)
  linarith [endpointRow_reciprocal_lower d hq 0,endpointRow_reciprocal_lower d hq L,
    hm 0,hm L]

/- A constant weight on the true grid is its value times its
true cardinality. -/
omit [CharZero K] in
theorem endpointGrid_const_weight (F G : RatFunc K) (L q : ℕ) (c : ℚ) :
    endpointSharedSum F G L q (fun _ _ _=>c)=
      c*((endpointSharedSum (V:=ℕ) F G L q (fun _ _ _=>1)):ℚ) := by
  have hc : (endpointGridPoints F G L q).card =
      endpointSharedSum (V:=ℕ) F G L q (fun _ _ _=>1) := by
    rw [Finset.card_eq_sum_ones,endpointGridPoints_sum F G L q (fun _ _ _=>(1:ℕ))]
  calc
    _ = ∑ _p∈endpointGridPoints F G L q,c :=
      (endpointGridPoints_sum F G L q (fun _ _ _=>c)).symm
    _ = ((endpointGridPoints F G L q).card:ℚ)*c := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by rw [hc,mul_comm]

/-- The global binomial-weight total in the actual grid is DZ by
the constant-polynomial instance of the true second trace, not
a further count assumption. -/
theorem endpointGrid_total_weight {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    endpointSharedSum F G L q (fun _ i _=>lateWeight q i.val)=
      (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
  have hd : (1:ℚ[X]).natDegree*F.num.natDegree<2*G.num.natDegree := by simp; omega
  have h := endpointSecondTrace_rational d (1:ℚ[X]) hd
  simp only [eval_one,one_mul,binomialWeight_eq_lateWeight,mean_eq_lateMean,Rat.cast_id] at h
  have h' : endpointSharedSum F G L q (fun _ i _=>lateWeight q i.val)-
      endpointSharedSum F G L q (fun _ _ _=>lateMean q)=0 := by
    simpa only [endpointSharedSum,Finset.sum_sub_distrib] using h
  rw [endpointGrid_const_weight,d.shared_count,heq,Nat.cast_mul,lateMean] at h'
  have hq' : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hmean : (lateZ q:ℚ)/(q:ℚ)*((q:ℚ)*(G.num.natDegree:ℚ))=
      (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hq',mul_comm]
  rw [hmean] at h'
  exact sub_eq_zero.mp h'

/-- The total actual trace weight is at most DZ, since each shared
root contributes B_i²/e rather than B_i². -/
theorem endpointTotal_row_weight {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    ∑ j∈Finset.range (L+1),endpointRowWeight F G q j≤
      (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
  rw [← endpointGrid_total_weight d hq hD heq]
  unfold endpointSharedSum endpointRowWeight
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a ha
  have he := d.multiplicity_pos j i.val a ha
  have he' : (0:ℚ)<(endpointMultiplicity F j a:ℚ) := by exact_mod_cast he
  have he₁ : (1:ℚ)≤(endpointMultiplicity F j a:ℚ) := by exact_mod_cast Nat.succ_le_of_lt he
  have hw : 0≤lateWeight q i.val := (show (0:ℚ)≤1 from zero_le_one).trans
    (lateWeight_bounds hq i.isLt).1
  have hmul : lateWeight q i.val≤lateWeight q i.val*(endpointMultiplicity F j a:ℚ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he₁ hw
  exact (div_le_iff₀ he').mpr hmul

def endpointSymTrace (T : ℚ[X]) (L : ℕ) : ℚ[X] :=
  C (1/2:ℚ)*(T+T.comp (C (L:ℚ)-X))

theorem endpointSymTrace_degree (T : ℚ[X]) (L : ℕ) :
    (endpointSymTrace T L).natDegree≤T.natDegree := by
  have hX : (C (L:ℚ)-X).natDegree≤1 := by
    have hC : (C (L:ℚ)).natDegree≤1 := by rw [natDegree_C]; omega
    have hX : (X:ℚ[X]).natDegree≤1 := natDegree_X_le
    simpa only [max_self] using natDegree_sub_le_of_le hC hX
  have hcomp : (T.comp (C (L:ℚ)-X)).natDegree≤T.natDegree :=
    natDegree_comp_le.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left T.natDegree hX)
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_add_le _ _).trans (max_le (le_refl _) hcomp))

theorem endpointSymTrace_eval (T : ℚ[X]) (L j : ℕ) (hj : j≤L) :
    (endpointSymTrace T L).eval (j:ℚ)=
      (T.eval (j:ℚ)+T.eval ((L-j:ℕ):ℚ))/2 := by
  simp only [endpointSymTrace,eval_mul,eval_C,eval_add,eval_comp,eval_sub,eval_X,
    Nat.cast_sub hj]
  ring

/-- Reflection preserves total weight for actual binomial squares. -/
theorem endpointBinomial_reflection (T : ℚ[X]) (L : ℕ) :
    ∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*T.eval ((L-j:ℕ):ℚ)=
      ∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*T.eval (j:ℚ) := by
  let f : Fin (L+1)→ℚ := fun j=>(Nat.choose L j.val:ℚ)^2*T.eval (j.val:ℚ)
  have h := Equiv.sum_comp (Fin.revPerm (n:=L+1)) f
  simp only [Fin.revPerm_apply] at h
  have hf (j : Fin (L+1)) : f j.rev =
      (Nat.choose L j.val:ℚ)^2*T.eval ((L-j.val:ℕ):ℚ) := by
    have hj : j.val≤L := by have := j.isLt; omega
    have hr : j.rev.val=L-j.val := by rw [Fin.val_rev]; omega
    change (Nat.choose L j.rev.val:ℚ)^2*T.eval (j.rev.val:ℚ)=_
    rw [hr,Nat.choose_symm hj]
  simp_rw [hf] at h
  rw [Fin.sum_univ_eq_sum_range (fun j=> (Nat.choose L j:ℚ)^2*T.eval ((L-j:ℕ):ℚ))] at h
  change _=∑ j : Fin (L+1),(Nat.choose L j.val:ℚ)^2*T.eval (j.val:ℚ) at h
  rw [Fin.sum_univ_eq_sum_range (fun j=>(Nat.choose L j:ℚ)^2*T.eval (j:ℚ))] at h
  exact h

/-- The actual symmetric trace satisfying all the bound inputs for
(L1), with exact degree and mass. This is an actual bridge from the
original shared grid into the projection step. In particular no
positivity of an unspecified complex polynomial is assumed. -/
theorem endpointGrid_longTraceBounds {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 3≤q) (hL : 0<L)
    (hM : 0<F.num.natDegree) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    ∃ T : ℚ[X], T.natDegree≤2*L/q ∧
      T.eval 0=T.eval (L:ℚ) ∧
      (∀ j : ℕ,j≤L → T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ)) ∧
      (F.num.natDegree:ℚ)/4≤T.eval 0 ∧
      (∀ j : ℕ,j≤L →
        0≤T.eval (j:ℚ) ∧
          (Nat.choose L j:ℚ)^2*T.eval (j:ℚ)≤
            (F.num.natDegree:ℚ)*centralWeight q) ∧
      (∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*T.eval (j:ℚ))≤
        (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
  have hq' : 0<q := by omega
  have htrace := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree
    L q d.trace.natDegree hM hq' heq d.trace_degree
  have hdiv : 2*L/q≤L := by
    by_contra! hh
    have hh' := Nat.mul_lt_mul_of_pos_right hh hq'
    have hle := Nat.div_mul_le_self (2*L) q
    have hLq : 2*L≤L*q := by
      rw [Nat.mul_comm 2 L]
      exact Nat.mul_le_mul_left L (by omega)
    omega
  obtain ⟨U,hU,hMap,hEval⟩ := endpointRationalTrace_exists d (htrace.trans hdiv)
  have hrow (j : ℕ) (hj : j≤L) :
      (Nat.choose L j:ℚ)^2*U.eval (j:ℚ)=endpointRowWeight F G q j := by
    have hc : (Nat.choose L j:ℚ)≠0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
    rw [hEval j hj,endpointRationalNode,endpointRowWeight]
    simp only [binomialWeight_eq_lateWeight,Rat.cast_id]
    field_simp [hc]
  have hUpos (j : ℕ) (hj : j≤L) : 0≤U.eval (j:ℚ) := by
    have hc : 0<(Nat.choose L j:ℚ)^2 := by
      have := Nat.choose_pos hj
      positivity
    have hw := (endpointRow_weight_bounds d hq' j).1
    rw [← hrow j hj] at hw
    exact nonneg_of_mul_nonneg_right hw hc
  have hUupper (j : ℕ) (hj : j≤L) :
      (Nat.choose L j:ℚ)^2*U.eval (j:ℚ)≤(F.num.natDegree:ℚ)*centralWeight q := by
    rw [hrow j hj]
    exact (endpointRow_weight_bounds d hq' j).2
  have hweight : (∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*U.eval (j:ℚ))≤
      (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
    calc
      _ = ∑ j∈Finset.range (L+1),endpointRowWeight F G q j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hrow j (by have := Finset.mem_range.mp hj; omega)
      _ ≤ _ := endpointTotal_row_weight d hq' hD heq
  let T := endpointSymTrace U L
  have hT0 : T.eval 0=(U.eval 0+U.eval (L:ℚ))/2 := by
    simpa only [T,Nat.cast_zero,Nat.sub_zero] using endpointSymTrace_eval U L 0 (Nat.zero_le _)
  have hTL : T.eval (L:ℚ)=(U.eval (L:ℚ)+U.eval 0)/2 := by
    simpa only [T,Nat.sub_self,Nat.cast_zero] using endpointSymTrace_eval U L L le_rfl
  have houter := endpointOuter_weight d hq' hL
  have hr0 := hrow 0 (Nat.zero_le L)
  have hrL := hrow L le_rfl
  simp only [Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_pow,one_mul,Nat.cast_zero] at hr0 hrL
  refine ⟨T,(endpointSymTrace_degree U L).trans (hU.trans htrace),?_ ,?_ ,?_ ,?_ ,?_⟩
  · linarith
  · intro j hj
    have hj' : L-j≤L := Nat.sub_le _ _
    rw [show T=endpointSymTrace U L by rfl,endpointSymTrace_eval U L j hj,
      endpointSymTrace_eval U L (L-j) hj',Nat.sub_sub_self hj]
    ring
  · rw [← hr0,← hrL] at houter
    linarith
  · intro j hj
    have hj' : L-j≤L := Nat.sub_le _ _
    have hsym := endpointSymTrace_eval U L j hj
    change T.eval (j:ℚ)=_ at hsym
    rw [hsym]
    constructor
    · linarith [hUpos j hj,hUpos (L-j) hj']
    · have h₀ := hUupper j hj
      have h₁ := hUupper (L-j) hj'
      rw [Nat.choose_symm hj] at h₁
      rw [show (Nat.choose L j:ℚ)^2*
        ((U.eval (j:ℚ)+U.eval ((L-j:ℕ):ℚ))/2)=
        ((Nat.choose L j:ℚ)^2*U.eval (j:ℚ)+
          (Nat.choose L j:ℚ)^2*U.eval ((L-j:ℕ):ℚ))/2 by ring]
      linarith
  · have hsum :
        (∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*T.eval (j:ℚ))=
        ∑ j∈Finset.range (L+1),(Nat.choose L j:ℚ)^2*U.eval (j:ℚ) := by
      calc
        _ = ∑ j∈Finset.range (L+1),
            ((Nat.choose L j:ℚ)^2*U.eval (j:ℚ)+
              (Nat.choose L j:ℚ)^2*U.eval ((L-j:ℕ):ℚ))/2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [endpointSymTrace_eval U L j (by have := Finset.mem_range.mp hj; omega)]
          ring
        _ = _ := by
          rw [← Finset.sum_div,Finset.sum_add_distrib,endpointBinomial_reflection]
          ring
    exact hsum.trans_le hweight

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRow_count_deficit
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRow_total_deficit
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointOuter_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRow_weight_bounds
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointReciprocal_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRow_reciprocal_lower
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointOuter_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGrid_const_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGrid_total_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointTotal_row_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSymTrace_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSymTrace_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointBinomial_reflection
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGrid_longTraceBounds
