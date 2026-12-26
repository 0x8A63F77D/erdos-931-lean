module
public import Conjectures.Erdos.P931.LowerEndpointShortClosure

/-!
# A third actual trace for three or four late labels

On q=3 or q=4 consecutive labels the square of the binomial weight
minus one is q*i*(q-1-i). Pull this actual quadratic in G back along
F using the already verified normalized fraction trace. The only
possible exclusive point is at parameter zero; if it exists, its
early label is unique. Multiplying the trace by a polynomial with a
zero at that label eliminates the exclusive contribution exactly.

This is the third trace in the frozen six-against-three/four proof.
The polynomial multiplier is arbitrary with the stated degree bound.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem endpointExclusiveRow [IsAlgClosed K] {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) :
    ∃ h : ℕ, h≤L ∧ ∀ j≤L,∀ a∈endpointExclusiveCell F G q j,j=h := by
  by_cases he : ∃ j≤L,∃ a∈endpointExclusiveCell F G q j,True
  · obtain ⟨h,hh,a,ha,_⟩ := he
    have ha0 := d.exclusive_at_zero h hh a ha
    subst a
    have hroot : (0:K)∈(F.num-C (h:K)*F.denom).roots :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have hden0 : F.denom.natDegree=0 := by
      by_contra! hn
      have hn' : 0<F.denom.natDegree := Nat.pos_of_ne_zero hn
      have hr : (0:K)∈(fibrePolynomial F.num F.denom.natDegree (h:K)).roots := by
        rwa [fibrePolynomial,← ratFunc_denom_eq_X_pow F hFroots]
      exact (fibre_root_nonzero F.num F.denom.natDegree
        (ratFunc_num_constant_ne_zero F hFroots hn') hn' (h:K) 0 hr) rfl
    have hden : F.denom=1 := by rw [ratFunc_denom_eq_X_pow F hFroots,hden0,pow_zero]
    have hvalue (j : ℕ) (hj : (0:K)∈(F.num-C (j:K)*F.denom).roots) :
        F.num.eval 0=(j:K) := by
      have hp : F.num-C (j:K)*F.denom≠0 := by
        rw [ratFunc_denom_eq_X_pow F hFroots,← fibrePolynomial]
        exact fibrePolynomial_nonzero F.num F.denom.natDegree hF (j:K)
      have hx := (mem_roots hp).mp hj
      simpa only [Polynomial.IsRoot,hden,eval_sub,eval_mul,eval_C,eval_one,mul_one,
        sub_eq_zero] using hx
    refine ⟨h,hh,?_⟩
    intro j hj a ha
    have ha0 := d.exclusive_at_zero j hj a ha
    subst a
    have hjroot : (0:K)∈(F.num-C (j:K)*F.denom).roots :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    exact Nat.cast_injective ((hvalue j hjroot).symm.trans (hvalue h hroot))
  · refine ⟨0,Nat.zero_le _,?_⟩
    intro j hj a ha
    exact (he ⟨j,hj,a,ha,trivial⟩).elim

/-- The exact degree-two weight identity on the two relevant late label
sets. Here q and i remain actual consecutive-label indices. -/
theorem endpointLateQuadratic_weight (q i : ℕ) (hq : q=3 ∨ q=4) (hi : i<q) :
    (q:ℚ)*(i:ℚ)*(((q-1:ℕ):ℚ)-(i:ℚ))=lateWeight q i-1 := by
  rcases hq with rfl|rfl <;> interval_cases i <;> decide +kernel

def endpointLateQuadraticNum (G : RatFunc K) (q : ℕ) : K[X] :=
    C (q:K)*(G.num*(C ((q-1:ℕ):K)*G.denom-G.num))

omit [CharZero K] [DecidableEq K] in
theorem endpointLateQuadratic_degree (G : RatFunc K) (q : ℕ)
    (hG : G.denom.natDegree<G.num.natDegree) :
    (endpointLateQuadraticNum G q).natDegree≤2*G.num.natDegree := by
  have hp : (C ((q-1:ℕ):K)*G.denom-G.num).natDegree≤G.num.natDegree := by
    have h₁ : (C ((q-1:ℕ):K)*G.denom).natDegree≤G.num.natDegree :=
      (natDegree_C_mul_le _ _).trans hG.le
    simpa only [max_self] using natDegree_sub_le_of_le h₁ (le_refl G.num.natDegree)
  unfold endpointLateQuadraticNum
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans (by rw [two_mul]; exact Nat.add_le_add_left hp _))

/- Its normalized evaluation at each actual late shared root is
exactly the arithmetic weight minus one. -/
omit [DecidableEq K] in
theorem endpointLateQuadratic_atMark [IsAlgClosed K] (G : RatFunc K) (q i : ℕ) (a : K)
    (hq : q=3 ∨ q=4) (hi : i<q)
    (hGroots : ∀ z∈G.denom.roots,z=0)
    (hG : G.denom.natDegree<G.num.natDegree) (ha : a≠0)
    (hm : a∈(G.num-C (i:K)*G.denom).roots) :
    (endpointLateQuadraticNum G q).eval a/a^(2*G.denom.natDegree)=
      (algebraMap ℚ K) (lateWeight q i-1) := by
  have hd : G.denom.eval a=a^G.denom.natDegree := by
    rw [ratFunc_denom_eq_X_pow G hGroots,eval_pow,eval_X,natDegree_X_pow]
  have hv := normalizedMapAt_mark G a (i:K) hGroots hG ha hm
  change G.num.eval a/G.denom.eval a=(i:K) at hv
  rw [hd] at hv
  have hv' := (div_eq_iff (pow_ne_zero _ ha)).mp hv
  have hw := congrArg (algebraMap ℚ K) (endpointLateQuadratic_weight q i hq hi)
  simp only [map_mul,map_sub,map_natCast,map_one] at hw
  rw [map_sub,map_one,← hw]
  simp only [endpointLateQuadraticNum,eval_mul,eval_C,eval_sub,hd,hv']
  rw [show a^(2*G.denom.natDegree)=(a^G.denom.natDegree)^2 by rw [← pow_mul,Nat.mul_comm]]
  field_simp [ha]

/-- Actual common-grid third trace, with the multiplier vanishing at
the unique possible exclusive row. Its construction uses the *same*
original maps, actual marked roots, and their actual multiplicities.
No statement about a compatible abstract integer table is assumed. -/
theorem actualEndpointThirdTrace [IsAlgClosed K] (F G : RatFunc K) (L q : ℕ)
    (hq : q=3 ∨ q=4)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) :
    ∃ h : ℕ,h≤L ∧ ∀ R : ℚ[X], R.eval (h:ℚ)=0 →
      R.natDegree+2*L/q<L →
      endpointSharedSum F G L q (fun j i a=>
        (-1:ℚ)^j*(Nat.choose L j:ℚ)*R.eval (j:ℚ)*
          (endpointMultiplicity F j a:ℚ)*(lateWeight q i.val-1))=0 := by
  have hq' : 0<q := by rcases hq with rfl|rfl <;> omega
  have hM : 0<F.num.natDegree := by omega
  have heq : L*F.num.natDegree=q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  obtain ⟨d⟩ := actualEndpointGridData F G L q hq'
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨h,hh,hex⟩ := endpointExclusiveRow d hFroots hF
  obtain ⟨_,_,_,_,hLate,_⟩ := actualEndpointMarkerGeometry F G L q hq'
    hFroots hGroots hF hG hmode hshare hend
  let P := endpointLateQuadraticNum G q
  obtain ⟨T,hT,hEval⟩ := normalizedFractionTrace_degree F G P 2 hFroots hF hG hmode
    (endpointLateQuadratic_degree G q hG)
  have ht := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree L q
    T.natDegree hM hq' heq hT
  let φ := algebraMap ℚ K
  refine ⟨h,hh,?_⟩
  intro R hz hdeg
  let S := R.map φ
  have hS : S.natDegree≤R.natDegree := natDegree_map_le
  have hST : (S*T).natDegree<L :=
    natDegree_mul_le.trans_lt ((Nat.add_le_add hS ht).trans_lt hdeg)
  have hAlt := endpointAlternatingSum (S*T) L hST
  have hmap (j : ℕ) : φ (R.eval (j:ℚ))=S.eval (j:K) := by
    rw [show S=R.map φ by rfl,← show φ (j:ℚ)=(j:K) by simp [φ],eval_map_apply]
  have hzero : S.eval (h:K)=0 := by rw [← hmap,hz,map_zero]
  apply φ.injective
  simp only [endpointSharedSum,map_zero,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast,hmap]
  calc
    _ = ∑ j∈Finset.range (L+1),(-1:K)^j*(Nat.choose L j:K)*
        S.eval (j:K)*T.eval (j:K) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j≤L := by have := Finset.mem_range.mp hj; omega
      let W : K→K := fun a=>(endpointMultiplicity F j a:K)*
        (P.eval a/a^(2*G.denom.natDegree))
      let b : K := (-1:K)^j*(Nat.choose L j:K)*S.eval (j:K)
      have hpart := endpointEarlyFibre_partition F G q j W hGroots hG
        (fun i a ha=>(hLate i.val i.isLt a ha).1)
      have htrace : T.eval (j:K)=
          ∑ a∈(F.num-C (j:K)*F.denom).roots.toFinset,W a := hEval _
      change _=b*T.eval (j:K)
      rw [htrace,← hpart,mul_add]
      have hexc : b*(∑ a∈endpointExclusiveCell F G q j,W a)=0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro a ha
        have he := hex j hj' a ha
        have hb : b=0 := by
          unfold b
          rw [he,hzero,mul_zero]
        rw [hb,zero_mul]
      rw [hexc,add_zero]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a ha
      have hmark := (Finset.mem_filter.mp ha).1
      have han := (hLate i.val i.isLt a (Multiset.mem_toFinset.mp hmark)).1
      have hw := endpointLateQuadratic_atMark G q i.val a hq i.isLt hGroots hG han
        (Multiset.mem_toFinset.mp hmark)
      change P.eval a/a^(2*G.denom.natDegree)=_ at hw
      simp only [W,b,hw]
      ring
    _ = 0 := by
      simpa only [eval_mul,mul_assoc] using hAlt

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointExclusiveRow
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateQuadratic_weight
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateQuadratic_degree
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateQuadratic_atMark
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEndpointThirdTrace
