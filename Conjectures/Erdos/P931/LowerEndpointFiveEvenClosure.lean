module
public import Conjectures.Erdos.P931.LowerEndpointThirdTraceFull
public import Conjectures.Erdos.P931.LowerEndpointFiveEvenArithmetic
public import Conjectures.Erdos.P931.UpperEndpointRealTransport

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace UpperEndpoint
open scoped BigOperators

/-- The even-exclusive (including no-exclusive) part of the five-early-label
lower endpoint, using actual third trace and the fixed five row ceilings. -/
theorem actualRatFunc_lowerEndpoint_five_even
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hGre : conjRat G=G)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (heven : ∀ j≤4,∀ a∈endpointExclusiveCell F G 3 j,j%2=0) : False := by
  obtain ⟨d⟩ := actualEndpointGridData F G 4 3 (by decide)
    hFroots hGroots hF hG hmode hshare hend
  have hM : 0<F.num.natDegree := by omega
  have heq : 4*F.num.natDegree=3*G.num.natDegree := by omega
  let A : ℚ[X] := C 18-C 3*X^2
  let P : ℚ[X] := C 124
  have hA : A.natDegree≤2 := by
    change (C (18:ℚ)-C 3*X^2).natDegree≤2
    exact (natDegree_sub_le_of_le (show (C (18:ℚ)).natDegree≤2 by simp)
      (natDegree_C_mul_X_pow_le (3:ℚ) 2)).trans (by omega)
  have hAe (j : ℕ) : A.eval (4-2*(j:ℚ))=fiveA j := by
    simp [A,fiveA]
    ring
  have hP : P.natDegree=0 := by simp [P]
  have hT := endpointDegreeRatio_trace F.num.natDegree G.num.natDegree 4 3
    d.trace.natDegree hM (by decide) heq d.trace_degree
  have hTraceA := endpointSecondTrace_rational d A
    ((Nat.mul_le_mul_right _ hA).trans_lt (by omega : 2*F.num.natDegree<2*G.num.natDegree))
  have hTraceP := endpointDifferenceTrace_rational d P (by rw [hP,zero_add]; omega)
  change endpointSharedSum F G 4 3 (fun j i _ => A.eval (4-2*(j:ℚ))*(binomialWeight (K:=ℚ) 3 i-(Nat.choose 4 2:ℚ)/3))=0 at hTraceA
  have hm' : (Nat.choose 4 2:ℚ)/3=2 := by decide +kernel
  simp only [hAe,binomialWeight_eq_lateWeight,hm',Rat.cast_id] at hTraceA
  have hpEval (x : ℚ) : P.eval x=124 := by simp [P]
  simp only [hpEval,binomialWeight_eq_lateWeight,Rat.cast_id] at hTraceP
  have hTraceP' : endpointSharedSum F G 4 3 (fun j i a =>
      fiveV j (lateWeight 3 i.val)/(endpointMultiplicity F j a:ℚ))=0 := by
    rw [← hTraceP]
    unfold endpointSharedSum
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    simp [fiveV,binom_eq_choose]
    ring
  let sharedK : ℚ := endpointSharedSum F G 4 3 (fun j i a =>
    (endpointMultiplicity F j a:ℚ)*fiveK j*(lateWeight 3 i.val-1))
  let excK : ℂ := ∑ j∈Finset.range 5,∑ a∈endpointExclusiveCell F G 3 j,
      (-1:ℂ)^j*(Nat.choose 4 j:ℂ)*6*(endpointMultiplicity F j a:ℂ)*
        ((endpointLateQuadraticNum G 3).eval a/a^(2*G.denom.natDegree))
  have hThird := actualEndpointThirdTrace_full F G 4 3 (Or.inl rfl)
    hFroots hGroots hF hG hmode hshare hend (C 6) (by simp)
  have hSharedCast :
      (algebraMap ℚ ℂ) sharedK = endpointSharedSum F G 4 3 (fun j i a=>
      (-1:ℂ)^j*(Nat.choose 4 j:ℂ)*6*(endpointMultiplicity F j a:ℂ)*
        (algebraMap ℚ ℂ (lateWeight 3 i.val-1))) := by
    unfold sharedK endpointSharedSum
    simp [map_sum,map_mul,fiveK,binom_eq_choose]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp only [eval_C,← hSharedCast] at hThird
  change (algebraMap ℚ ℂ) sharedK+excK=0 at hThird
  have hThirdRe : (sharedK:ℝ)+excK.re=0 := by
    have h := congrArg Complex.re hThird
    change ((sharedK:ℂ)+excK).re=(0:ℂ).re at h
    simpa only [Complex.add_re,Complex.zero_re,Complex.ratCast_re] using h
  have hPointSum : 800*(F.num.natDegree:ℚ)+sharedK ≤
      endpointSharedSum F G 4 3 (fun j _ a => (endpointMultiplicity F j a:ℚ)*fiveH j) := by
    have h : endpointSharedSum F G 4 3 (fun j i a =>
        200-fiveA j*(lateWeight 3 i.val-2)-fiveV j (lateWeight 3 i.val)/(endpointMultiplicity F j a:ℚ)+
          (endpointMultiplicity F j a:ℚ)*fiveK j*(lateWeight 3 i.val-1)) ≤
        endpointSharedSum F G 4 3 (fun j _ a => (endpointMultiplicity F j a:ℚ)*fiveH j) := by
      unfold endpointSharedSum
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro a ha
      exact fivePoint_bound j i.val (endpointMultiplicity F j a)
        (by have := Finset.mem_range.mp hj; omega) i.isLt (d.multiplicity_pos _ _ _ ha)
    unfold endpointSharedSum at hTraceA hTraceP' h ⊢
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
    rw [hTraceA,hTraceP',sub_zero,sub_zero] at h
    have hcount : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,(200:ℚ)) =
        800*(F.num.natDegree:ℚ) := by
      -- Transfer exact cardinality with the ordinary rational cast.
      have hc := congrArg (fun n : ℕ => (n:ℚ)) d.shared_count
      simp only [endpointSharedSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_one] at hc
      have hc' : (∑ j∈Finset.range 5,∑ i : Fin 3,∑ a∈endpointSharedCell F G j i.val,(1:ℚ)) =
          4*(F.num.natDegree:ℚ) := by simpa using hc
      rw [show 800*(F.num.natDegree:ℚ)=200*(4*(F.num.natDegree:ℚ)) by ring,← hc']
      simp only [Finset.mul_sum,mul_one]
    rw [hcount] at h
    exact h
  have hExcBound : excK.re ≤ ∑ j∈Finset.range 5,∑ a∈endpointExclusiveCell F G 3 j,
      (endpointMultiplicity F j a:ℝ)*(fiveH j:ℝ) := by
    unfold excK
    rw [← Complex.coe_reAddGroupHom]
    simp only [map_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j≤4 := by have := Finset.mem_range.mp hj; omega
    apply Finset.sum_le_sum
    intro a ha
    have ha0 := d.exclusive_at_zero j hj' a ha
    have hjEven := heven j hj' a ha
    subst a
    have hFd0 : F.denom.natDegree=0 := by
      by_contra! hn
      have hroot : (0:ℂ)∈(fibrePolynomial F.num F.denom.natDegree (j:ℂ)).roots := by
        rw [fibrePolynomial,← ratFunc_denom_eq_X_pow F hFroots]
        exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1
      exact (fibre_root_nonzero F.num F.denom.natDegree
        (ratFunc_num_constant_ne_zero F hFroots (Nat.pos_of_ne_zero hn)) (Nat.pos_of_ne_zero hn) (j:ℂ) 0 hroot) rfl
    have hGd0 : G.denom.natDegree=0 := by
      rcases hmode with ⟨_,h⟩|⟨h,_⟩
      · exact h
      · omega
    have hGden : G.denom=1 := by rw [ratFunc_denom_eq_X_pow G hGroots,hGd0,pow_zero]
    have hy : (G.num.eval 0).im=0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact (conjFixed_realCoeffs G hGre).1 0
    have hsgn : (-1:ℂ)^j=1 := by interval_cases j <;> norm_num at hjEven <;> norm_num
    have hyReal : G.num.eval 0 = ((G.num.eval 0).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using hy
    have hquad : ((endpointLateQuadraticNum G 3).eval 0/(0:ℂ)^(2*G.denom.natDegree)) =
        ((3*(G.num.eval 0).re*(2-(G.num.eval 0).re):ℝ):ℂ) := by
      rw [hGd0,Nat.mul_zero,pow_zero,div_one]
      simp [endpointLateQuadraticNum,hGden]
      conv_lhs => rw [hyReal]
      ring
    rw [hsgn,hquad]
    simp [Complex.coe_reAddGroupHom,Complex.mul_re,Complex.mul_im]
    have hb : (18:ℝ)*(binom 4 j:ℚ)≤(fiveH j:ℝ) := by exact_mod_cast fiveEven_exclusive_bound j hj' hjEven
    have he : 0≤(endpointMultiplicity F j (0:ℂ):ℝ) := by positivity
    rw [binom_eq_choose] at hb
    push_cast at hb
    have hc : (0:ℝ)≤(Nat.choose 4 j:ℝ) := by positivity
    have hpoly : 3*(G.num.eval 0).re*(2-(G.num.eval 0).re)≤3 := by
      nlinarith [sq_nonneg ((G.num.eval 0).re-1)]
    have hp := mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by positivity : 0≤6*(Nat.choose 4 j:ℝ)) he)
    have hp' := mul_le_mul_of_nonneg_right hb he
    nlinarith only [hp,hp']
  have hCap : ((endpointSharedSum F G 4 3 (fun j _ a =>
      (endpointMultiplicity F j a:ℚ)*fiveH j)):ℝ) +
      (∑ j∈Finset.range 5,∑ a∈endpointExclusiveCell F G 3 j,
        (endpointMultiplicity F j a:ℝ)*(fiveH j:ℝ)) = 796*(F.num.natDegree:ℝ) := by
    push_cast
    unfold endpointSharedSum
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j∈Finset.range 5, (F.num.natDegree:ℝ)*(fiveH j:ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [← Finset.sum_mul,← add_mul]
        congr 1
        exact_mod_cast d.row_budget j
      _ = _ := by rw [← Finset.mul_sum,← Rat.cast_sum,fiveH_sum]; norm_num; ring
  have hp : (800:ℝ)*(F.num.natDegree:ℝ)+(sharedK:ℝ) ≤
      ((endpointSharedSum F G 4 3 (fun j _ a =>
      (endpointMultiplicity F j a:ℚ)*fiveH j)):ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hPointSum
    simp only [endpointSharedSum,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat] at h ⊢
    exact h
  have hMp : (0:ℝ)<(F.num.natDegree:ℝ) := by exact_mod_cast hM
  linarith only [hp,hExcBound,hThirdRe,hCap,hMp]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_five_even
