module
public import Conjectures.Erdos.P931.LowerEndpointLongTraceBounds

/-!
# Actual near-ratio weighted moment and loss accounting

The row deficiency is the exact shared-point multiplicity loss, including
the possible exclusive point. The second trace with A=X² links the
unweighted second moment to the binomial-weighted one. The reciprocal
trace loses at most B_*² M/2 of the total binomial weight. All sums below
are over the literal shared cells of the original normalized rational
maps, not arbitrary arrays of multiplicities.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section

def endpointNearX (L j : ℕ) : ℚ := (L:ℚ)-2*(j:ℚ)

theorem endpointNearX_sq_bounds (L j : ℕ) (hj : j≤L) :
    0≤(endpointNearX L j)^2 ∧ (endpointNearX L j)^2≤(L:ℚ)^2 := by
  refine ⟨sq_nonneg _,?_⟩
  have h : (L:ℚ)^2-(endpointNearX L j)^2=4*(j:ℚ)*((L:ℚ)-(j:ℚ)) := by
    unfold endpointNearX
    ring
  have hjq : (j:ℚ)≤(L:ℚ) := by exact_mod_cast hj
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hjq)

private theorem endpointSum_nat (N : ℕ) :
    ∑ j∈Finset.range N,(j:ℚ)=(N:ℚ)*((N:ℚ)-1)/2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

private theorem endpointSum_nat_sq (N : ℕ) :
    ∑ j∈Finset.range N,(j:ℚ)^2=(N:ℚ)*((N:ℚ)-1)*(2*(N:ℚ)-1)/6 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem endpointNearX_sum_sq (L : ℕ) :
    ∑ j∈Finset.range (L+1),(endpointNearX L j)^2=
      ((L:ℚ)+1)*(L:ℚ)*((L:ℚ)+2)/3 := by
  calc
    _ = ∑ j∈Finset.range (L+1),((L:ℚ)^2-4*(L:ℚ)*(j:ℚ)+4*(j:ℚ)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold endpointNearX
      ring
    _ = ((L:ℚ)+1)*(L:ℚ)^2-
        (4*(L:ℚ))*(∑ j∈Finset.range (L+1),(j:ℚ))+
        4*(∑ j∈Finset.range (L+1),(j:ℚ)^2) := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      simp only [Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ = _ := by
      rw [endpointSum_nat,endpointSum_nat_sq,Nat.cast_add,Nat.cast_one]
      ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def endpointNearUnweighted (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j _ _=>(endpointNearX L j)^2)

def endpointNearWeighted (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j i _=>(endpointNearX L j)^2*lateWeight q i.val)

def endpointNearReciprocalMass (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j i a=>lateWeight q i.val/(endpointMultiplicity F j a:ℚ))

def endpointNearReciprocalMoment (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j i a=>
    (endpointNearX L j)^2*(lateWeight q i.val/(endpointMultiplicity F j a:ℚ)))

def endpointNearLoss (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j i a=>
    lateWeight q i.val-lateWeight q i.val/(endpointMultiplicity F j a:ℚ))

def endpointNearLostMoment (F G : RatFunc K) (L q : ℕ) : ℚ :=
  endpointSharedSum F G L q (fun j i a=>(endpointNearX L j)^2*
    (lateWeight q i.val-lateWeight q i.val/(endpointMultiplicity F j a:ℚ)))

/- The unweighted moment on the actual grid is the row count times X². -/
omit [CharZero K] in
theorem endpointNearUnweighted_rows (F G : RatFunc K) (L q : ℕ) :
    endpointNearUnweighted F G L q=
      ∑ j∈Finset.range (L+1),(endpointNearX L j)^2*(endpointRowCount F G q j:ℚ) := by
  unfold endpointNearUnweighted endpointSharedSum endpointRowCount
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/- The lost multiplicity can remove at most L² M of the unweighted sum. -/
omit [CharZero K] in
theorem endpointNearUnweighted_lower {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) :
    (F.num.natDegree:ℚ)*(L:ℚ)*(((L:ℚ)^2+2)/3)≤endpointNearUnweighted F G L q := by
  have hdef : (∑ j∈Finset.range (L+1),(endpointNearX L j)^2*
      (endpointRowDeficit F G q j:ℚ))≤(L:ℚ)^2*(F.num.natDegree:ℚ) := by
    calc
      _ ≤ ∑ j∈Finset.range (L+1),(L:ℚ)^2*(endpointRowDeficit F G q j:ℚ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j≤L := by have := Finset.mem_range.mp hj; omega
        exact mul_le_mul_of_nonneg_right (endpointNearX_sq_bounds L j hj').2 (by positivity)
      _ = _ := by rw [← Finset.mul_sum,← Nat.cast_sum,endpointRow_total_deficit d]
  have hrow (j : ℕ) : (endpointRowCount F G q j:ℚ)+(endpointRowDeficit F G q j:ℚ)=
      (F.num.natDegree:ℚ) := by exact_mod_cast endpointRow_count_deficit d j
  have hraw : endpointNearUnweighted F G L q =
      (F.num.natDegree:ℚ)*(∑ j∈Finset.range (L+1),(endpointNearX L j)^2)-
        ∑ j∈Finset.range (L+1),(endpointNearX L j)^2*(endpointRowDeficit F G q j:ℚ) := by
    rw [endpointNearUnweighted_rows,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (endpointRowCount F G q j:ℚ)=(F.num.natDegree:ℚ)-
      (endpointRowDeficit F G q j:ℚ) by linarith only [hrow j]]
    ring
  rw [hraw,endpointNearX_sum_sq]
  have hh := sub_le_sub_left hdef ((F.num.natDegree:ℚ)*
      (((L:ℚ)+1)*(L:ℚ)*((L:ℚ)+2)/3))
  calc
    _ = (F.num.natDegree:ℚ)*(((L:ℚ)+1)*(L:ℚ)*((L:ℚ)+2)/3)-
      (L:ℚ)^2*(F.num.natDegree:ℚ) := by ring
    _ ≤ _ := hh

/-- The second true trace with A(X)=X² gives the exact equality of
the two normalized weighted means in the frozen argument. -/
theorem endpointNearWeighted_eq {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hql : q<L)
    (hM : 0<F.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    endpointNearWeighted F G L q=lateMean q*endpointNearUnweighted F G L q := by
  have hd : ((X:ℚ[X])^2).natDegree*F.num.natDegree<2*G.num.natDegree := by
    apply endpointDegreeRatio_strict F.num.natDegree G.num.natDegree L q _ hM heq
    have hx : ((X:ℚ[X])^2).natDegree≤2 := natDegree_X_pow_le 2
    exact (Nat.mul_le_mul_right _ hx).trans_lt (by omega)
  have htr := endpointSecondTrace_rational d ((X:ℚ[X])^2) hd
  simp only [eval_pow,eval_X,binomialWeight_eq_lateWeight,mean_eq_lateMean,Rat.cast_id] at htr
  change endpointSharedSum F G L q (fun j i _=>(endpointNearX L j)^2*
    (lateWeight q i.val-lateMean q))=0 at htr
  have hsplit : endpointSharedSum F G L q (fun j i _=>(endpointNearX L j)^2*
      (lateWeight q i.val-lateMean q))=endpointNearWeighted F G L q-
        endpointSharedSum F G L q (fun j _ _=>(endpointNearX L j)^2*lateMean q) := by
    simp only [endpointSharedSum,endpointNearWeighted,mul_sub,Finset.sum_sub_distrib]
  have hmul : endpointSharedSum F G L q (fun j _ _=>(endpointNearX L j)^2*lateMean q)=
      lateMean q*endpointNearUnweighted F G L q := by
    unfold endpointNearUnweighted endpointSharedSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsplit,hmul] at htr
  exact sub_eq_zero.mp htr

/-- The genuine rational inequality V ≥ (L²+2)/3, with its actual
positive normalization DZ left multiplied through. -/
theorem endpointNearWeighted_lower {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hql : q<L)
    (hM : 0<F.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    (G.num.natDegree:ℚ)*(lateZ q:ℚ)*(((L:ℚ)^2+2)/3)≤endpointNearWeighted F G L q := by
  have hmean : 0≤lateMean q := by unfold lateMean; positivity
  have h := mul_le_mul_of_nonneg_left (endpointNearUnweighted_lower d) hmean
  rw [← endpointNearWeighted_eq d hql hM heq] at h
  have heq' : (L:ℚ)*(F.num.natDegree:ℚ)=(q:ℚ)*(G.num.natDegree:ℚ) := by
    exact_mod_cast heq
  have hq' : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hcalc : lateMean q*((F.num.natDegree:ℚ)*(L:ℚ)*(((L:ℚ)^2+2)/3)) =
      (G.num.natDegree:ℚ)*(lateZ q:ℚ)*(((L:ℚ)^2+2)/3) := by
    unfold lateMean
    calc
      _ = ((lateZ q:ℚ)/(q:ℚ)*((L:ℚ)*(F.num.natDegree:ℚ)))*(((L:ℚ)^2+2)/3) := by ring
      _ = _ := by
        rw [heq',← mul_assoc ((lateZ q:ℚ)/(q:ℚ)),div_mul_cancel₀ _ hq']
        ring
  rwa [hcalc] at h

/-- Integral e is essential: 1−1/e≤(e−1)/2. Multiply by the
actual positive binomial weight and its upper bound B_*². -/
theorem endpointNearPointLoss (e : ℕ) (he : 0<e) (v B : ℚ)
    (hv : 0≤v) (hB : v≤B) :
    0≤v-v/(e:ℚ) ∧ v-v/(e:ℚ)≤B/2*((e-1:ℕ):ℚ) := by
  have heq : (0:ℚ)<(e:ℚ) := by exact_mod_cast he
  have he1 : (1:ℚ)≤(e:ℚ) := by exact_mod_cast Nat.succ_le_of_lt he
  have ht : (1:ℚ)/(e:ℚ)≤1 := (div_le_iff₀ heq).mpr (by simpa using he1)
  have hrec := endpointReciprocal_bound e he 1 (by decide)
  have hrec' : (3:ℚ)≤(e:ℚ)+2*(1/(e:ℚ)) := by
    rw [← mul_div_assoc,mul_one]
    simpa only [mul_one] using hrec
  have hfrac : 1-1/(e:ℚ)≤((e:ℚ)-1)/2 := by linarith
  have hs : (0:ℚ)≤((e:ℚ)-1)/2 := by linarith
  have hform : v-v/(e:ℚ)=v*(1-1/(e:ℚ)) := by ring
  constructor
  · rw [hform]
    exact mul_nonneg hv (sub_nonneg.mpr ht)
  · rw [hform,Nat.cast_sub (Nat.succ_le_of_lt he),Nat.cast_one]
    calc
      _ ≤ v*(((e:ℚ)-1)/2) := mul_le_mul_of_nonneg_left hfrac hv
      _ ≤ B*(((e:ℚ)-1)/2) := mul_le_mul_of_nonneg_right hB hs
      _ = _ := by ring

/- The exact genuine shared-point loss is at most B_*² M/2. -/
omit [CharZero K] in
theorem endpointNearLoss_bound {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) :
    0≤endpointNearLoss F G L q ∧
      endpointNearLoss F G L q≤centralWeight q/2*(F.num.natDegree:ℚ) := by
  have hpoint (j : ℕ) (i : Fin q) (a : K) (ha : a∈endpointSharedCell F G j i.val) :=
    endpointNearPointLoss (endpointMultiplicity F j a) (d.multiplicity_pos j i.val a ha)
      (lateWeight q i.val) (centralWeight q)
      ((show (0:ℚ)≤1 by decide).trans (lateWeight_bounds hq i.isLt).1)
      (lateWeight_bounds hq i.isLt).2
  constructor
  · unfold endpointNearLoss endpointSharedSum
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg (fun a ha=>(hpoint j i a ha).1)
  · calc
      _ ≤ endpointSharedSum F G L q (fun j _ a=>
          centralWeight q/2*((endpointMultiplicity F j a-1:ℕ):ℚ)) := by
        unfold endpointNearLoss endpointSharedSum
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun a ha=>(hpoint j i a ha).2)
      _ = centralWeight q/2*((endpointSharedSum (V:=ℕ) F G L q
          (fun j _ a=>endpointMultiplicity F j a-1)):ℚ) := by
        simp only [endpointSharedSum,Nat.cast_sum,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast d.loss_le)
        (by unfold centralWeight; positivity)

theorem endpointNearMass_balance {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q)
    (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    endpointNearReciprocalMass F G L q+endpointNearLoss F G L q=
      (G.num.natDegree:ℚ)*(lateZ q:ℚ) := by
  rw [← endpointGrid_total_weight d hq hD heq]
  unfold endpointNearReciprocalMass endpointNearLoss endpointSharedSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

/- The weighted moment splits exactly into the reciprocal moment and
the moment of the removed weight, on the same marked grid. -/
omit [CharZero K] in
theorem endpointNearMoment_balance (F G : RatFunc K) (L q : ℕ) :
    endpointNearWeighted F G L q=
      endpointNearReciprocalMoment F G L q+endpointNearLostMoment F G L q := by
  unfold endpointNearWeighted endpointNearReciprocalMoment endpointNearLostMoment endpointSharedSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [CharZero K] in
theorem endpointNearLostMoment_bound {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) :
    endpointNearLostMoment F G L q≤(L:ℚ)^2*endpointNearLoss F G L q := by
  unfold endpointNearLostMoment endpointNearLoss endpointSharedSum
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hx := (endpointNearX_sq_bounds L j (by have := Finset.mem_range.mp hj; omega)).2
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a ha
  have he := endpointNearPointLoss (endpointMultiplicity F j a)
    (d.multiplicity_pos j i.val a ha) (lateWeight q i.val) (centralWeight q)
    ((show (0:ℚ)≤1 by decide).trans (lateWeight_bounds hq i.isLt).1)
    (lateWeight_bounds hq i.isLt).2
  exact mul_le_mul_of_nonneg_right hx he.1

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearX_sq_bounds
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearX_sum_sq
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearUnweighted_rows
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearUnweighted_lower
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearWeighted_eq
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearWeighted_lower
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearPointLoss
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearLoss_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearMass_balance
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearMoment_balance
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearLostMoment_bound
