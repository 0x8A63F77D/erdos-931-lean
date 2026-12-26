module
public import Conjectures.Erdos.P931.LowerEndpointNearMoments
public import Conjectures.Erdos.P931.LowerEndpointNearGrid
public import Conjectures.Erdos.P931.LowerEndpointInterpolation

/-!
# The true symmetric trace bound in the near lower-endpoint range

A trace polynomial of degree at most three, after actual reflection,
has node values a+b X_j². At the minimum node a+bδ≥0. The exact moments
give R S₂−S₄=δ(R S₀−S₂) and R S₀≥S₂. Hence the asserted trace bound
is the product of two nonnegative factors, for either sign of b.

The final theorem uses the true U from rational descent of the actual
trace, symmetrizes it, transports both mass and second moment back to
the literal shared cells, and joins the genuine V/loss inequalities.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section

theorem endpointNearR_baseline (L : ℕ) (hL : 10≤L) :
    0≤endpointNearR L*endpointEarlyMoment L 0-endpointEarlyMoment L 2 := by
  rw [endpointEarlyMoment_zero,endpointEarlyMoment_two L (by omega)]
  have hLq : (10:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have hl : 0≤(L:ℚ) := by positivity
  have hd1 : 0<2*(L:ℚ)-1 := by linarith
  have hd3 : 0<2*(L:ℚ)-3 := by linarith
  have hz : 0≤endpointEarlyZ L := by unfold endpointEarlyZ; positivity
  have hh : (L:ℚ)^2/(2*(L:ℚ)-1)≤endpointNearR L := by
    unfold endpointNearR
    apply (div_le_div_iff₀ hd1 hd3).mpr
    have hid : (L:ℚ)*(3*(L:ℚ)-4+4*((L%2:ℕ):ℚ))*(2*(L:ℚ)-1)-
          (L:ℚ)^2*(2*(L:ℚ)-3)=
        (L:ℚ)*(4*((L:ℚ)-1)^2+4*((L%2:ℕ):ℚ)*(2*(L:ℚ)-1)) := by ring
    apply sub_nonneg.mp
    rw [hid]
    exact mul_nonneg hl (add_nonneg (by positivity)
      (mul_nonneg (by positivity) hd1.le))
  apply sub_nonneg.mpr
  have h := mul_le_mul_of_nonneg_right hh hz
  calc
    _ = ((L:ℚ)^2/(2*(L:ℚ)-1))*endpointEarlyZ L := by ring
    _ ≤ _ := h

theorem endpointNearR_le_fraction (L : ℕ) (hL : 10≤L) :
    endpointNearR L≤3*(L:ℚ)^2/(2*(L:ℚ)-3) := by
  unfold endpointNearR
  have hLq : (10:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have hd : 0≤2*(L:ℚ)-3 := by linarith
  have hp : ((L%2:ℕ):ℚ)≤1 := by exact_mod_cast (show L%2≤1 by omega)
  have h : (L:ℚ)*(3*(L:ℚ)-4+4*((L%2:ℕ):ℚ))≤3*(L:ℚ)^2 := by
    calc
      _ ≤ (L:ℚ)*(3*(L:ℚ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  exact div_le_div_of_nonneg_right h hd

theorem endpointNearR_le_Lsq (L : ℕ) (hL : 10≤L) :
    endpointNearR L≤(L:ℚ)^2 := by
  have hLq : (10:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have hd : 0<2*(L:ℚ)-3 := by linarith
  apply (endpointNearR_le_fraction L hL).trans
  apply (div_le_iff₀ hd).mpr
  have h : (3:ℚ)≤2*(L:ℚ)-3 := by linarith
  calc
    _ = (L:ℚ)^2*3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

def endpointSymAffineA (T : ℚ[X]) (L : ℕ) : ℚ :=
  T.coeff 0+T.coeff 1*(L:ℚ)/2+T.coeff 2*(L:ℚ)^2/4+T.coeff 3*(L:ℚ)^3/8
def endpointSymAffineB (T : ℚ[X]) (L : ℕ) : ℚ :=
  T.coeff 2/4+3*(L:ℚ)*T.coeff 3/8

/-- Actual reflection and degree≤3 imply the affine form at all nodes.
The reflected monomial expansion was already proved generically. -/
theorem endpointSymAffine_eval (T : ℚ[X]) (L j : ℕ)
    (hd : T.natDegree≤3) (hj : j≤L)
    (hsym : ∀ j≤L,T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ)) :
    T.eval (j:ℚ)=endpointSymAffineA T L+endpointSymAffineB T L*(endpointNearX L j)^2 := by
  rw [reflectedTrace_eval T L j 4 (by omega) hj hsym]
  norm_num [Finset.sum_range_succ,reflectedPower,Nat.cast_sub hj,endpointSymAffineA,
    endpointSymAffineB,endpointNearX]
  ring

theorem endpointSymAffine_min (T : ℚ[X]) (L : ℕ)
    (hd : T.natDegree≤3)
    (hsym : ∀ j≤L,T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ))
    (hn : ∀ j≤L,0≤T.eval (j:ℚ)) :
    0≤endpointSymAffineA T L+endpointSymAffineB T L*((L%2:ℕ):ℚ) := by
  have hj : L/2≤L := Nat.div_le_self _ _
  have hx : endpointNearX L (L/2)=((L%2:ℕ):ℚ) := by
    have hnat : L=2*(L/2)+L%2 := by omega
    have hcast : (L:ℚ)=2*((L/2:ℕ):ℚ)+((L%2:ℕ):ℚ) := by exact_mod_cast hnat
    unfold endpointNearX
    linarith
  have hp : (((L%2:ℕ):ℚ))^2=((L%2:ℕ):ℚ) := by
    have h : L%2=0 ∨ L%2=1 := by omega
    rcases h with h|h <;> norm_num [h]
  have h := hn (L/2) hj
  rw [endpointSymAffine_eval T L (L/2) hd hj hsym,hx,hp] at h
  exact h

def endpointNearTraceMass (T : ℚ[X]) (L : ℕ) : ℚ :=
  ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*T.eval (j:ℚ)
def endpointNearTraceMoment (T : ℚ[X]) (L : ℕ) : ℚ :=
  ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*(endpointNearX L j)^2*T.eval (j:ℚ)

theorem endpointNearTrace_bound (T : ℚ[X]) (L : ℕ) (hL : 10≤L)
    (hd : T.natDegree≤3)
    (hsym : ∀ j≤L,T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ))
    (hn : ∀ j≤L,0≤T.eval (j:ℚ)) :
    endpointNearTraceMoment T L≤endpointNearR L*endpointNearTraceMass T L := by
  let a := endpointSymAffineA T L
  let b := endpointSymAffineB T L
  have hmass : endpointNearTraceMass T L=
      a*endpointEarlyMoment L 0+b*endpointEarlyMoment L 2 := by
    unfold endpointNearTraceMass endpointEarlyMoment
    simp only [pow_zero,mul_one,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [endpointSymAffine_eval T L j hd (by have := Finset.mem_range.mp hj; omega) hsym]
    change (L.choose j:ℚ)^2*(a+b*(endpointNearX L j)^2)=_
    unfold endpointNearX
    ring
  have hmoment : endpointNearTraceMoment T L=
      a*endpointEarlyMoment L 2+b*endpointEarlyMoment L 4 := by
    unfold endpointNearTraceMoment endpointEarlyMoment
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [endpointSymAffine_eval T L j hd (by have := Finset.mem_range.mp hj; omega) hsym]
    change (L.choose j:ℚ)^2*(endpointNearX L j)^2*(a+b*(endpointNearX L j)^2)=_
    unfold endpointNearX
    ring
  have hrel : endpointNearR L*endpointEarlyMoment L 2-endpointEarlyMoment L 4 =
      ((L%2:ℕ):ℚ)*(endpointNearR L*endpointEarlyMoment L 0-endpointEarlyMoment L 2) := by
    linear_combination -(endpointNearR_identity L hL)
  have hmin : 0≤a+b*((L%2:ℕ):ℚ) := endpointSymAffine_min T L hd hsym hn
  have h := mul_nonneg hmin (endpointNearR_baseline L hL)
  apply sub_nonneg.mp
  calc
    0 ≤ (a+b*((L%2:ℕ):ℚ))*
        (endpointNearR L*endpointEarlyMoment L 0-endpointEarlyMoment L 2) := h
    _ = a*(endpointNearR L*endpointEarlyMoment L 0-endpointEarlyMoment L 2)+
        b*(endpointNearR L*endpointEarlyMoment L 2-endpointEarlyMoment L 4) := by rw [hrel]; ring
    _ = _ := by rw [hmass,hmoment]; ring

/-- Reflection of the *second* weighted moment, as distinct from
the total mass reflection already verified for the long case. -/
theorem endpointNearMoment_reflection (f : ℕ→ℚ) (L : ℕ) :
    ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*(endpointNearX L j)^2*f (L-j)=
      ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*(endpointNearX L j)^2*f j := by
  let g : Fin (L+1)→ℚ := fun j=>(L.choose j.val:ℚ)^2*(endpointNearX L j.val)^2*f j.val
  have h := Equiv.sum_comp (Fin.revPerm (n:=L+1)) g
  simp only [Fin.revPerm_apply] at h
  have hg (j : Fin (L+1)) : g j.rev =
      (L.choose j.val:ℚ)^2*(endpointNearX L j.val)^2*f (L-j.val) := by
    have hj : j.val≤L := by have := j.isLt; omega
    have hr : j.rev.val=L-j.val := by rw [Fin.val_rev]; omega
    have hx : endpointNearX L (L-j.val)=-(endpointNearX L j.val) := by
      unfold endpointNearX
      rw [Nat.cast_sub hj]
      ring
    change (L.choose j.rev.val:ℚ)^2*(endpointNearX L j.rev.val)^2*f j.rev.val=_
    rw [hr,Nat.choose_symm hj,hx]
    ring
  simp_rw [hg] at h
  rw [Fin.sum_univ_eq_sum_range (fun j=>(L.choose j:ℚ)^2*(endpointNearX L j)^2*f (L-j))] at h
  change _=∑ j : Fin (L+1),(L.choose j.val:ℚ)^2*(endpointNearX L j.val)^2*f j.val at h
  rw [Fin.sum_univ_eq_sum_range (fun j=>(L.choose j:ℚ)^2*(endpointNearX L j)^2*f j)] at h
  exact h

theorem endpointNearTraceMass_sym (T : ℚ[X]) (L : ℕ) :
    endpointNearTraceMass (endpointSymTrace T L) L=endpointNearTraceMass T L := by
  unfold endpointNearTraceMass
  calc
    _ = ∑ j∈Finset.range (L+1),
        ((L.choose j:ℚ)^2*T.eval (j:ℚ)+(L.choose j:ℚ)^2*T.eval ((L-j:ℕ):ℚ))/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [endpointSymTrace_eval T L j (by have := Finset.mem_range.mp hj; omega)]
      ring
    _ = _ := by
      rw [←Finset.sum_div,Finset.sum_add_distrib,endpointBinomial_reflection]
      ring

theorem endpointNearTraceMoment_sym (T : ℚ[X]) (L : ℕ) :
    endpointNearTraceMoment (endpointSymTrace T L) L=endpointNearTraceMoment T L := by
  unfold endpointNearTraceMoment
  calc
    _ = ∑ j∈Finset.range (L+1),
        ((L.choose j:ℚ)^2*(endpointNearX L j)^2*T.eval (j:ℚ)+
          (L.choose j:ℚ)^2*(endpointNearX L j)^2*T.eval ((L-j:ℕ):ℚ))/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [endpointSymTrace_eval T L j (by have := Finset.mem_range.mp hj; omega)]
      ring
    _ = _ := by
      have hreflect : (∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*
          (endpointNearX L j)^2*T.eval ((L-j:ℕ):ℚ))=
          ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*(endpointNearX L j)^2*T.eval (j:ℚ) :=
        endpointNearMoment_reflection (fun j=>T.eval (j:ℚ)) L
      rw [←Finset.sum_div,Finset.sum_add_distrib,hreflect]
      ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The actual reciprocal moment is controlled by R times its own
actual mass, with no hypothesis about a chosen affine trace. -/
theorem endpointNearActualTrace_bound {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hnear : L<2*q)
    (hL : 10≤L) (hM : 0<F.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    endpointNearReciprocalMoment F G L q≤endpointNearR L*endpointNearReciprocalMass F G L q := by
  have hd3 : 2*L/q≤3 := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_right q (show 4≤2*L/q by omega)
    have hb := Nat.div_mul_le_self (2*L) q
    omega
  have htrace := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree L q
    d.trace.natDegree hM hq heq d.trace_degree
  obtain ⟨U,hU,_,hEval⟩ := endpointRationalTrace_exists d (htrace.trans (hd3.trans (by omega)))
  have hrow (j : ℕ) (hj : j≤L) :
      (L.choose j:ℚ)^2*U.eval (j:ℚ)=endpointRowWeight F G q j := by
    have hc : (L.choose j:ℚ)≠0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
    rw [hEval j hj,endpointRationalNode,endpointRowWeight]
    simp only [binomialWeight_eq_lateWeight,Rat.cast_id]
    field_simp [hc]
  have hUpos (j : ℕ) (hj : j≤L) : 0≤U.eval (j:ℚ) := by
    have hc : 0<(L.choose j:ℚ)^2 := by
      have := Nat.choose_pos hj
      positivity
    have hw := (endpointRow_weight_bounds d hq j).1
    rw [←hrow j hj] at hw
    exact nonneg_of_mul_nonneg_right hw hc
  let T := endpointSymTrace U L
  have hT : T.natDegree≤3 := (endpointSymTrace_degree U L).trans (hU.trans (htrace.trans hd3))
  have hsym (j : ℕ) (hj : j≤L) : T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ) := by
    have hj' : L-j≤L := Nat.sub_le _ _
    rw [show T=endpointSymTrace U L by rfl,endpointSymTrace_eval U L j hj,
      endpointSymTrace_eval U L (L-j) hj',Nat.sub_sub_self hj]
    ring
  have hTpos (j : ℕ) (hj : j≤L) : 0≤T.eval (j:ℚ) := by
    rw [show T=endpointSymTrace U L by rfl,endpointSymTrace_eval U L j hj]
    linarith [hUpos j hj,hUpos (L-j) (Nat.sub_le _ _)]
  have hMassU : endpointNearTraceMass U L=endpointNearReciprocalMass F G L q := by
    unfold endpointNearTraceMass endpointNearReciprocalMass endpointSharedSum
    apply Finset.sum_congr rfl
    intro j hj
    exact hrow j (by have := Finset.mem_range.mp hj; omega)
  have hMomentU : endpointNearTraceMoment U L=endpointNearReciprocalMoment F G L q := by
    unfold endpointNearTraceMoment endpointNearReciprocalMoment endpointSharedSum
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (L.choose j:ℚ)^2*(endpointNearX L j)^2*U.eval (j:ℚ)=
      (endpointNearX L j)^2*((L.choose j:ℚ)^2*U.eval (j:ℚ)) by ring,
      hrow j (by have := Finset.mem_range.mp hj; omega),endpointRowWeight]
    simp only [Finset.mul_sum]
  have hb := endpointNearTrace_bound T L hL hT hsym hTpos
  rw [show T=endpointSymTrace U L by rfl,endpointNearTraceMass_sym,
    endpointNearTraceMoment_sym,hMassU,hMomentU] at hb
  exact hb

/-- Combine both genuine trace and true multiplicity loss. -/
theorem endpointNearWeighted_upper {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hnear : L<2*q)
    (hL : 10≤L) (hM : 0<F.num.natDegree) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    endpointNearWeighted F G L q≤
      endpointNearR L*((G.num.natDegree:ℚ)*(lateZ q:ℚ))+
        ((L:ℚ)^2-endpointNearR L)*(centralWeight q/2*(F.num.natDegree:ℚ)) := by
  have hmass := endpointNearMass_balance d hq hD heq
  have hr : 0≤(L:ℚ)^2-endpointNearR L := sub_nonneg.mpr (endpointNearR_le_Lsq L hL)
  calc
    _ = endpointNearReciprocalMoment F G L q+endpointNearLostMoment F G L q :=
      endpointNearMoment_balance F G L q
    _ ≤ endpointNearR L*endpointNearReciprocalMass F G L q+
        (L:ℚ)^2*endpointNearLoss F G L q :=
      add_le_add (endpointNearActualTrace_bound d hq hnear hL hM heq)
        (endpointNearLostMoment_bound d hq)
    _ = endpointNearR L*((G.num.natDegree:ℚ)*(lateZ q:ℚ))+
        ((L:ℚ)^2-endpointNearR L)*endpointNearLoss F G L q := by rw [←hmass]; ring
    _ ≤ _ := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (endpointNearLoss_bound d hq).2 hr)

def endpointNearRho (q L : ℕ) : ℚ :=
  (q:ℚ)*centralWeight q/(2*(L:ℚ)*(lateZ q:ℚ))

/-- The near-ratio scalar obstruction from the actual rational maps.
Only the last uniform scalar inequality about R and rho remains. -/
theorem endpointNearActual_obstruction {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 0<q) (hql : q<L) (hnear : L<2*q)
    (hL : 10≤L) (hM : 0<F.num.natDegree) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    ((L:ℚ)^2+2)/3≤endpointNearR L+((L:ℚ)^2-endpointNearR L)*endpointNearRho q L := by
  have hz : (0:ℚ)<(lateZ q:ℚ) := by
    unfold lateZ
    rw [binom_eq_choose]
    exact_mod_cast Nat.choose_pos (show q-1≤2*q-2 by omega)
  have hLpos : (0:ℚ)<(L:ℚ) := by exact_mod_cast (show 0<L by omega)
  have hDpos : (0:ℚ)<(G.num.natDegree:ℚ) := by exact_mod_cast hD
  have heq' : (L:ℚ)*(F.num.natDegree:ℚ)=(q:ℚ)*(G.num.natDegree:ℚ) := by exact_mod_cast heq
  have hMratio : (F.num.natDegree:ℚ)=(q:ℚ)*(G.num.natDegree:ℚ)/(L:ℚ) :=
    (eq_div_iff hLpos.ne').mpr (by simpa only [mul_comm (F.num.natDegree:ℚ)] using heq')
  have hLossEq : centralWeight q/2*(F.num.natDegree:ℚ)=
      ((G.num.natDegree:ℚ)*(lateZ q:ℚ))*endpointNearRho q L := by
    rw [hMratio]
    unfold endpointNearRho
    field_simp [hLpos.ne',hz.ne']
  have h := (endpointNearWeighted_lower d hq hql hM heq).trans
    (endpointNearWeighted_upper d hq hnear hL hM hD heq)
  rw [hLossEq] at h
  have hcap : ((G.num.natDegree:ℚ)*(lateZ q:ℚ))*(((L:ℚ)^2+2)/3)≤
      ((G.num.natDegree:ℚ)*(lateZ q:ℚ))*
        (endpointNearR L+((L:ℚ)^2-endpointNearR L)*endpointNearRho q L) := by
    calc
      _ ≤ endpointNearR L*((G.num.natDegree:ℚ)*(lateZ q:ℚ))+
          ((L:ℚ)^2-endpointNearR L)*(((G.num.natDegree:ℚ)*(lateZ q:ℚ))*endpointNearRho q L) := h
      _ = _ := by ring
  by_contra! hbad
  exact (not_lt_of_ge hcap) (mul_lt_mul_of_pos_left hbad (mul_pos hDpos hz))

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearR_baseline
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearR_le_Lsq
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSymAffine_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSymAffine_min
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearTrace_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearMoment_reflection
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearTraceMass_sym
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearTraceMoment_sym
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearActualTrace_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearWeighted_upper
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearActual_obstruction
