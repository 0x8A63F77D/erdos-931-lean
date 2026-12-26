module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderPole

@[expose] public section

/-!
# Single-pole closed-weight divisor vanishing

The integer-slope projective test needs closed pole weights, and
the top-weight group need not have a unique dominant column.
For one common pole and at most one actual exclusive mark, the
precise divisor debit differs from the usual strict-weight proof:
an exclusive point costs at most n, not n plus its positive marked
multiplicity. Restoring that extra debit makes equality of weights
sufficient. We prove actual rational coefficient vanishing for the
whole finite-correct first-order expression; no noncancellation or
tied-leading coefficient assumption.

Source: integer-jet-projective.md §2 at eab2b373, audited final
no-Sabatino chain. Reuses real Laurent expansions and genuine
finite mark multiplicities from GeneralFirstOrderLocal/Pole.
-/
namespace Conjectures.Erdos.P931.IntegerClosedDivisor

open Polynomial GeneralFirstOrder
open scoped LaurentSeries BigOperators
noncomputable section

variable {K : Type*} [Field K] {ι : Type*} {n : ℕ}

/-- Closed weight upper bound for the actual pole orders M,D. -/
def closedWeightBudget (k l M D n A B : ℕ) : ℤ :=
  (((k:ℤ)-1)*n-(k:ℤ)*A)*M-(l:ℤ)*B*D

/-- A lower order bound on the transported differential at infinity
gives the same bound on the true differential divisor, even when
its leading terms cancel. -/
theorem infinity_lower_nonzero (ψ : RatFunc K) (nz : ψ≠0) (r : ℤ)
    (h : jetOrder r (inverseJacobian^n * infRatAlg ψ)) :
    r ≤ infinityOrder ψ-2*n := by
  obtain ⟨a,b⟩ := infinityLead ψ nz
  have hJ : jetOrder (-2) (inverseJacobian (K := K)) := by
    intro t ht
    simp [inverseJacobian,ne_of_lt ht]
  have hJc : (inverseJacobian (K:=K)).coeff (-2)≠0 := by simp [inverseJacobian]
  obtain ⟨q,qc⟩ := polePowLeading _ hJ n
  have t := jetOrder_mul q a
  have e := coeff_mul_at_bound q a
  rw [qc] at e
  have hc := e.trans_ne (mul_ne_zero (pow_ne_zero _ hJc) b)
  have ho := exactOrder_of_coeff t hc
  have hb := order_of_jetOrder h (HahnSeries.ne_zero_of_coeff_ne_zero hc)
  rw [ho] at hb
  omega

variable [DecidableEq K] [CharZero K]

/-- An actual exclusive finite point consumes at most the bare
n-fold logarithmic pole, without subtracting its positive marked
multiplicity a second time. -/
theorem exclusive_bound (I J : Finset K) (F G : InfinityPoleMap K) (a : K)
    (hf : a∉F.poles) (hg : a∉G.poles)
    (s : Finset ι) (w : ι→K) (c : ι→Col n)
    (he : a∈exceptional I J F G)
    (nz : coefficient I J F.map G.map s w c≠0) :
    -(n:ℤ)≤finiteOrder (coefficient I J F.map G.map s w c) a := by
  have hx := mapRegular F a hf
  have hy := mapRegular G a hg
  have he' : (a∈F.marks I ∧ a∉G.marks J) ∨
      (a∈G.marks J ∧ a∉F.marks I) := by
    simpa [exceptional,hf] using he
  rcases he' with ⟨hm,hk⟩|⟨hk,hm⟩
  · obtain ⟨_,_,_,_,ho,_⟩ := atMark F I a hm
    have hp := logRegular G J a hg hk
    have q := clearedRegular s w c hx hy (-1) ho (lower hp (by omega))
    have h := localBound a nz (by rw [localCoefficient]; exact q)
    nlinarith only [h]
  · obtain ⟨_,_,_,_,hp,_⟩ := atMark G J a hk
    have ho := logRegular F I a hf hm
    have q := clearedRegular s w c hx hy (-1) (lower ho (by omega)) hp
    have h := localBound a nz (by rw [localCoefficient]; exact q)
    nlinarith only [h]

/-- Nonnegative multiplicity cost incorrectly debited by the cruder
strict bound at an exclusive point. It is restored for closed weights. -/
def closedSlack (I J : Finset K) (F G : InfinityPoleMap K) (A B : ℕ) (a : K) : ℤ :=
  if a∈exceptional I J F G then
    (A:ℤ)*mult F I a+(B:ℤ)*mult G J a
  else 0

omit [CharZero K] in
theorem closedSlack_nonneg (I J : Finset K) (F G : InfinityPoleMap K) (A B : ℕ)
    (a : K) : 0≤closedSlack I J F G A B a := by
  unfold closedSlack
  split <;> positivity

/-- The restored cost is strictly positive at any exclusive mark
of the one-pole situation, where no finite poles are present. -/
theorem closedSlack_pos (I J : Finset K) (F G : InfinityPoleMap K) (a : K)
    (A B : ℕ) (hA : 0<A) (hB : 0<B) (ha : a∉F.poles)
    (he : a∈exceptional I J F G) :
    0<closedSlack I J F G A B a := by
  have he' : (a∈F.marks I ∧ a∉G.marks J) ∨
      (a∈G.marks J ∧ a∉F.marks I) := by simpa [exceptional,ha] using he
  rw [closedSlack,ite_eq_left he]
  rcases he' with ⟨hm,_⟩|⟨hk,_⟩
  · obtain ⟨_,_,hx,_,_,_⟩ := atMark F I a hm
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hA) (by exact_mod_cast hx)) (by positivity)
  · obtain ⟨_,_,hy,_,_,_⟩ := atMark G J a hk
    exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by exact_mod_cast hB) (by exact_mod_cast hy))

/-- The actual finite bound, retaining the exact positive exclusive
multiplicity credit. All shared points use the full actual TaylorOK. -/
theorem closed_finite_bound (I J : Finset K) (F G : InfinityPoleMap K) (a : K)
    (hf : a∉F.poles) (hg : a∉G.poles) (A B : ℕ)
    (s : Finset ι) (w : ι→K) (c : ι→Col n)
    (ht : TaylorOK I J A B s w c) (nz : coefficient I J F.map G.map s w c≠0) :
    -(A:ℤ)*mult F I a-(B:ℤ)*mult G J a-
      (n:ℤ)*(if a∈exceptional I J F G then 1 else 0)+
      closedSlack I J F G A B a ≤ finiteOrder (coefficient I J F.map G.map s w c) a := by
  by_cases he : a∈exceptional I J F G
  · have h := exclusive_bound I J F G a hf hg s w c he nz
    simp only [closedSlack,he,↓reduceIte,mul_one]
    nlinarith only [h]
  · simpa only [closedSlack,he,↓reduceIte,add_zero] using
      finiteAway I J F G a hf hg A B s w c ht nz

omit [DecidableEq K] in
/-- At infinity of the true single-pole model, the closed weight
bound controls the order even if many columns share the highest
weight. We use a sum of order bounds, not a nonzero top coefficient. -/
theorem closed_infinity_bound (I J : Finset K) (F G : InfinityPoleMap K)
    (hQF : F.Q=0) (hQG : G.Q=0) (A B : ℕ)
    (s : Finset ι) (w : ι→K) (c : ι→Col n)
    (hw : ∀ i∈s,weight I.card J.card (c i) (F.M:ℤ) (G.M:ℤ)≤
      closedWeightBudget I.card J.card F.M G.M n A B)
    (nz : coefficient I J F.map G.map s w c≠0) :
    (I.card:ℤ)*A*F.M+(J.card:ℤ)*B*G.M-n≤
      infinityOrder (coefficient I J F.map G.map s w c)-2*n := by
  have hm : 0<(F.M:ℤ) := by exact_mod_cast F.M_pos
  have hd : 0<(G.M:ℤ) := by exact_mod_cast G.M_pos
  have hfm : infinityOrder F.map=-(F.M:ℤ) := by
    change -((F.M:ℤ)-(F.Q:ℤ))=_
    rw [hQF,Nat.cast_zero,sub_zero]
  have hgd : infinityOrder G.map=-(G.M:ℤ) := by
    change -((G.M:ℤ)-(G.Q:ℤ))=_
    rw [hQG,Nat.cast_zero,sub_zero]
  have hX := infinityLead F.map (mapNe F)
  have hY := infinityLead G.map (mapNe G)
  rw [hfm] at hX
  rw [hgd] at hY
  obtain ⟨ho,oc⟩ := poleLog I hm hX.1 hX.2
  obtain ⟨hp,pc⟩ := poleLog J hd hY.1 hY.2
  let r : ℤ := (I.card:ℤ)*A*F.M+(J.card:ℤ)*B*G.M-n
  have hR : jetOrder r (inverseJacobian^n *
      infRatAlg (coefficient I J F.map G.map s w c)) := by
    rw [infinityTransport]
    unfold clearedEval
    apply orderSum
    intro i hi
    have ht := (clearedLead I.card J.card (c i) hX.1 hY.1 ho hp hX.2 hY.2 oc pc).1
    have ht' := jetOrder_mul (seriesConstant_order (w i)) ht
    apply lower ht'
    have H := hw i hi
    unfold closedWeightBudget at H
    dsimp [r]
    nlinarith only [H]
  exact infinity_lower_nonzero _ nz r hR

variable [IsAlgClosed K]

/-- Closed-weight finite-correct kernel vanishes identically on the
actual normalized map pair. This is the precise one-pole closed
divisor criterion of integer-jet-projective §2. The loss from real
exclusive points is counted with their actual multiplicities. -/
theorem singlePole_closed_weight_vanishes (I J : Finset K) (F G : InfinityPoleMap K)
    (hF : F.poles=∅) (hG : G.poles=∅)
    (hj : (exceptional I J F G).card≤1)
    (A B : ℕ) (hn : 0<n) (hA : 0<A) (hB : 0<B)
    (s : Finset ι) (w : ι→K) (c : ι→Col n)
    (ht : TaylorOK I J A B s w c)
    (hw : ∀ i∈s,weight I.card J.card (c i) (F.M:ℤ) (G.M:ℤ)≤
      closedWeightBudget I.card J.card F.M G.M n A B) :
    coefficient I J F.map G.map s w c=0 := by
  let ψ := coefficient I J F.map G.map s w c
  change ψ=0
  by_contra nz
  let E := exceptional I J F G
  let T := finiteSupport ψ ∪ F.marks I ∪ G.marks J ∪ E
  have hT0 : finiteSupport ψ⊆T := by unfold T; grind
  have hTF : F.marks I⊆T := by unfold T; grind
  have hTG : G.marks J⊆T := by unfold T; grind
  have hTE : E⊆T := by unfold T; grind
  have hQF : F.Q=0 := by
    have h := poleTotal F (∅:Finset K) (by simp [hF])
    simpa using h.symm
  have hQG : G.Q=0 := by
    have h := poleTotal G (∅:Finset K) (by simp [hG])
    simpa using h.symm
  have hMF : ∑ a∈T,(mult F I a:ℤ)=(I.card:ℤ)*F.M := by
    exact_mod_cast multTotal F I T hTF
  have hMG : ∑ a∈T,(mult G J a:ℤ)=(J.card:ℤ)*G.M := by
    exact_mod_cast multTotal G J T hTG
  have hE : T.filter (fun a => a∈E)=E := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun ha => ⟨hTE ha,ha⟩⟩
  have hEj : ∑ a∈T,(if a∈E then (1:ℤ) else 0)=(E.card:ℤ) := by
    rw [← Finset.sum_filter,hE,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hfin0 := Finset.sum_le_sum (s:=T) (fun a _ha =>
    closed_finite_bound I J F G a (by simp [hF]) (by simp [hG]) A B
      s w c ht nz)
  change T.sum (fun a => -(A:ℤ)*mult F I a-(B:ℤ)*mult G J a-
      (n:ℤ)*(if a∈E then 1 else 0)+closedSlack I J F G A B a) ≤
      T.sum (fun a => finiteOrder ψ a) at hfin0
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hfin0
  rw [hMF,hMG,hEj] at hfin0
  have hSn : 0≤∑ a∈T,closedSlack I J F G A B a :=
    Finset.sum_nonneg (fun a _ => closedSlack_nonneg I J F G A B a)
  have hmargin : 0<(n:ℤ)*(1-(E.card:ℤ))+∑ a∈T,closedSlack I J F G A B a := by
    by_cases hE0 : E.card=0
    · rw [hE0,Nat.cast_zero,sub_zero,mul_one]
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hn) hSn
    · have hE1 : E.card=1 := by
        change E.card≤1 at hj
        omega
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<E.card)
      have hpos := closedSlack_pos I J F G a A B hA hB (by simp [hF]) ha
      have hle : closedSlack I J F G A B a≤∑ b∈T,closedSlack I J F G A B b :=
        Finset.single_le_sum (fun b _ => closedSlack_nonneg I J F G A B b) (hTE ha)
      rw [hE1,Nat.cast_one,sub_self,mul_zero,zero_add]
      exact hpos.trans_le hle
  have hinf := closed_infinity_bound I J F G hQF hQG A B s w c hw nz
  change (I.card:ℤ)*A*F.M+(J.card:ℤ)*B*G.M-n ≤ infinityOrder ψ-2*n at hinf
  have hdiv := divisor_sum ψ nz T hT0
  nlinarith only [hfin0,hinf,hdiv,hmargin]

end
end Conjectures.Erdos.P931.IntegerClosedDivisor

#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.infinity_lower_nonzero
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.exclusive_bound
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.closedSlack_nonneg
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.closedSlack_pos
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.closed_finite_bound
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.closed_infinity_bound
#print axioms Conjectures.Erdos.P931.IntegerClosedDivisor.singlePole_closed_weight_vanishes
