module
public import Conjectures.Erdos.P931.LowerEndpointGridData
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Rational descent of the actual endpoint traces

The first trace fixes each consecutive node value as a rational
number, even when the parameter roots and rational maps lie in an
algebraically closed field. Lagrange interpolation on just enough
distinct nodes therefore descends the *actual trace polynomial* to Q
without enlarging its degree. The second trace descends by the same
injective cast. The true marked grid is also a finite set of labelled
points, suitable for the already verified arithmetic inequalities.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The rational node value forced by the actual shared roots. -/
def endpointRationalNode (F G : RatFunc K) (L q j : ℕ) : ℚ :=
  (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
    binomialWeight (K:=ℚ) q i/(endpointMultiplicity F j a:ℚ))/
      (Nat.choose L j:ℚ)^2

theorem endpointRationalNode_cast {F G : RatFunc K} {L q : ℕ}
    (D : EndpointGridData F G L q) (j : ℕ) (hj : j ≤ L) :
    (endpointRationalNode F G L q j:K)=D.trace.eval (j:K) := by
  have hc : (Nat.choose L j:K)≠0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (Nat.choose_pos hj))
  have h := D.first_trace j hj
  simp only [binomialWeight] at h
  unfold endpointRationalNode
  change (algebraMap ℚ K) (_ / _) = D.trace.eval (j:K)
  simp only [binomialWeight,map_div₀,map_sum,map_pow,map_natCast]
  apply (div_eq_iff (pow_ne_zero _ hc)).mpr
  rw [← h,mul_comm]

/-- The actual first trace polynomial is the image of a rational
polynomial of no higher degree. The assumption on degree is automatic
in the lower-endpoint range L>q≥3, after using the degree ratio.
All node equalities hold for the same original grid. -/
theorem endpointRationalTrace_exists {F G : RatFunc K} {L q : ℕ}
    (D : EndpointGridData F G L q) (hd : D.trace.natDegree ≤ L) :
    ∃ T : ℚ[X], T.natDegree≤D.trace.natDegree ∧
      T.map (algebraMap ℚ K)=D.trace ∧
      ∀ j : ℕ,j ≤ L → T.eval (j:ℚ)=endpointRationalNode F G L q j := by
  let n := D.trace.natDegree
  let s := Finset.range (n+1)
  let vQ : ℕ→ℚ := fun j=>(j:ℚ)
  let vK : ℕ→K := fun j=>(j:K)
  let r := endpointRationalNode F G L q
  let T := Lagrange.interpolate s vQ r
  have hQ : Set.InjOn vQ s := fun _ _ _ _ h=>Nat.cast_injective h
  have hK : Set.InjOn vK s := fun _ _ _ _ h=>Nat.cast_injective h
  have hcard : s.card=n+1 := Finset.card_range _
  have hdeg := Lagrange.degree_interpolate_le r hQ
  rw [hcard,Nat.add_sub_cancel] at hdeg
  have hn : T.natDegree≤n := natDegree_le_of_degree_le hdeg
  have hmap : T.map (algebraMap ℚ K)=D.trace := by
    have hdeg₁ : (T.map (algebraMap ℚ K)).degree < s.card := by
      rw [hcard]
      exact (degree_map_le.trans hdeg).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    have hdeg₂ : D.trace.degree < s.card := by
      rw [hcard]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    apply eq_of_degrees_lt_of_eval_index_eq s hK hdeg₁ hdeg₂
    intro j hj
    have hj' : j≤L := by
      have hs : j<n+1 := Finset.mem_range.mp hj
      change n≤L at hd
      omega
    have he := Lagrange.eval_interpolate_at_node r hQ hj
    change T.eval (j:ℚ)=r j at he
    change (T.map (algebraMap ℚ K)).eval (j:K)=D.trace.eval (j:K)
    calc
      _ = (algebraMap ℚ K) (T.eval (j:ℚ)) := by
        rw [← show (algebraMap ℚ K) (j:ℚ)=(j:K) by simp,eval_map_apply]
      _ = (algebraMap ℚ K) (r j) := congrArg (algebraMap ℚ K) he
      _ = _ := endpointRationalNode_cast D j hj'
  refine ⟨T,hn,hmap,?_⟩
  intro j hj
  apply (algebraMap ℚ K).injective
  rw [← eval_map_apply,hmap,map_natCast]
  exact (endpointRationalNode_cast D j hj).symm

/-- The same affine reverse trace vanishes over Q. This uses the
actual second trace on the mapped rational polynomial and injectivity
of Q→K, not a new hypothesis about rational multiplicities. -/
theorem endpointSecondTrace_rational {F G : RatFunc K} {L q : ℕ}
    (D : EndpointGridData F G L q) (A : ℚ[X])
    (hdeg : A.natDegree*F.num.natDegree<2*G.num.natDegree) :
    endpointSharedSum F G L q (fun j i _=>
      A.eval ((L:ℚ)-2*(j:ℚ))*
        (binomialWeight (K:=ℚ) q i-(Nat.choose (2*(q-1)) (q-1):ℚ)/(q:ℚ)))=0 := by
  let φ := algebraMap ℚ K
  have hd : (A.map φ).natDegree*F.num.natDegree<2*G.num.natDegree :=
    (Nat.mul_le_mul_right _ natDegree_map_le).trans_lt hdeg
  have he (j : ℕ) : φ (A.eval ((L:ℚ)-2*(j:ℚ))) =
      (A.map φ).eval ((L:K)-2*(j:K)) := by
    rw [← eval_map_apply]
    congr 1
    simp [φ]
  apply φ.injective
  simp only [endpointSharedSum,map_zero,map_sum,map_mul,map_sub,map_div₀,map_natCast,map_pow,
    binomialWeight,he]
  exact D.second_trace (A.map φ) hd

/-- Alternating binomial difference vanishes below the number of
differences. This is the top-coefficient identity for actual Lagrange
interpolation, with the erased factorial product already proved. -/
theorem endpointAlternatingSum (P : K[X]) (L : ℕ) (hd : P.natDegree<L) :
    ∑ j∈Finset.range (L+1),(-1:K)^j*(Nat.choose L j:K)*P.eval (j:K)=0 := by
  let s := consecutiveLabels (K:=K) (L+1)
  have hs : s.card=L+1 := consecutiveLabels_card _
  have hinj : Set.InjOn (fun x : K=>x) s := fun _ _ _ _ h=>h
  have hdeg : P.degree<s.card := by
    rw [hs]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree<L+1 by omega))
  have h := Lagrange.coeff_eq_sum hinj hdeg
  rw [hs,Nat.add_sub_cancel,coeff_eq_zero_of_natDegree_lt hd] at h
  have hz : ∑ j∈Finset.range (L+1),P.eval (j:K)/
      endpointLabelFactor s (j:K)=0 := by
    change 0=∑ x∈s,P.eval x/endpointLabelFactor s x at h
    rw [show s=consecutiveLabels (K:=K) (L+1) by rfl,consecutiveLabels,
      Finset.sum_image (fun _ _ _ _ h=>Nat.cast_injective h)] at h
    exact h.symm
  let C := (-1:K)^L*(L.factorial:K)
  calc
    _ = ∑ j∈Finset.range (L+1),C*(P.eval (j:K)/endpointLabelFactor s (j:K)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j≤L := by have := Finset.mem_range.mp hj; omega
      have hf := endpointLabelFactor_consecutive (K:=K) j (L-j)
      rw [Nat.add_sub_of_le hj'] at hf
      have hf' : endpointLabelFactor s (j:K)≠0 := by
        change endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K)≠0
        rw [hf]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hchoose : (Nat.choose L j:K)*(j.factorial:K)*((L-j).factorial:K)=
          (L.factorial:K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
      have hfactor : (-1:K)^j*(Nat.choose L j:K)*endpointLabelFactor s (j:K)=C := by
        change (-1:K)^j*(Nat.choose L j:K)*
          endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K)=C
        rw [hf]
        calc
          _ = ((-1:K)^j*(-1)^(L-j))*
              ((Nat.choose L j:K)*(j.factorial:K)*((L-j).factorial:K)) := by ring
          _ = C := by rw [← pow_add,Nat.add_sub_of_le hj',hchoose]
      rw [← hfactor]
      field_simp [hf']
    _ = C*(∑ j∈Finset.range (L+1),P.eval (j:K)/endpointLabelFactor s (j:K)) :=
      (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hz,mul_zero]

/-- The rational finite-difference trace on the actual grid. The
polynomial multiplying T is evaluated at L−2j, as in the manuscript. -/
theorem endpointDifferenceTrace_rational {F G : RatFunc K} {L q : ℕ}
    (D : EndpointGridData F G L q) (P : ℚ[X])
    (hd : P.natDegree+D.trace.natDegree<L) :
    endpointSharedSum F G L q (fun j i a=>
      ((-1:ℚ)^j*P.eval ((L:ℚ)-2*(j:ℚ))*binomialWeight (K:=ℚ) q i/
        (Nat.choose L j:ℚ))/(endpointMultiplicity F j a:ℚ))=0 := by
  obtain ⟨T,hT,hMap,hEval⟩ := endpointRationalTrace_exists D (by omega)
  let Xj : ℚ[X] := C (L:ℚ)-C (2:ℚ)*X
  have hX : Xj.natDegree≤1 := by
    have hl : (C (L:ℚ)).natDegree≤1 := by rw [natDegree_C]; omega
    have hr : (C (2:ℚ)*X).natDegree≤1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    simpa only [Xj,max_self] using natDegree_sub_le_of_le hl hr
  have hP : (P.comp Xj).natDegree≤P.natDegree := by
    exact natDegree_comp_le.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left P.natDegree hX)
  have hprod : (P.comp Xj*T).natDegree<L :=
    (natDegree_mul_le.trans (Nat.add_le_add hP hT)).trans_lt hd
  have h := endpointAlternatingSum (P.comp Xj*T) L hprod
  simp only [eval_mul,eval_comp,Xj,eval_sub,eval_C,eval_X] at h
  have hrow (j : ℕ) (hj : j≤L) :
      (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
        ((-1:ℚ)^j*P.eval ((L:ℚ)-2*(j:ℚ))*binomialWeight (K:=ℚ) q i/
          (Nat.choose L j:ℚ))/(endpointMultiplicity F j a:ℚ)) =
        (-1:ℚ)^j*(Nat.choose L j:ℚ)*(P.eval ((L:ℚ)-2*(j:ℚ))*T.eval (j:ℚ)) := by
    let Cj := (Nat.choose L j:ℚ)
    let W := (-1:ℚ)^j*P.eval ((L:ℚ)-2*(j:ℚ))
    have hc : Cj≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
    have hnode : (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
        binomialWeight (K:=ℚ) q i/(endpointMultiplicity F j a:ℚ)) =
          Cj^2*T.eval (j:ℚ) := by
      rw [hEval j hj,endpointRationalNode]
      change _=Cj^2*(_/Cj^2)
      field_simp [hc]
    change (∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
      (W*binomialWeight (K:=ℚ) q i/Cj)/(endpointMultiplicity F j a:ℚ)) =
      (-1:ℚ)^j*Cj*(P.eval ((L:ℚ)-2*(j:ℚ))*T.eval (j:ℚ))
    calc
      _ = (W/Cj)*(∑ i : Fin q,∑ a∈endpointSharedCell F G j i.val,
          binomialWeight (K:=ℚ) q i/(endpointMultiplicity F j a:ℚ)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [hnode]; dsimp only [W]; field_simp [hc]
  unfold endpointSharedSum
  calc
    _ = ∑ j∈Finset.range (L+1),(-1:ℚ)^j*(Nat.choose L j:ℚ)*
        (P.eval ((L:ℚ)-2*(j:ℚ))*T.eval (j:ℚ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hrow j (by have := Finset.mem_range.mp hj; omega)
    _ = 0 := h

/-- Finite set of genuine shared points, with their row and column
labels retained. The index is a dependent pair, not an abstract
number of marks. -/
def endpointGridPoints (F G : RatFunc K) (L q : ℕ) :
    Finset (Σ _j : ℕ, Σ _i : Fin q, K) :=
  (Finset.range (L+1)).sigma (fun j=>
    (Finset.univ : Finset (Fin q)).sigma (fun i=>endpointSharedCell F G j i.val))

omit [CharZero K] in
theorem endpointGridPoints_sum {V : Type*} [AddCommMonoid V]
    (F G : RatFunc K) (L q : ℕ) (W : ℕ→Fin q→K→V) :
    ∑ p∈endpointGridPoints F G L q,W p.1 p.2.1 p.2.2 =
      endpointSharedSum F G L q W := by
  simp only [endpointGridPoints,Finset.sum_sigma,endpointSharedSum]

omit [CharZero K] in
theorem endpointGridPoints_mem (F G : RatFunc K) (L q : ℕ)
    (p : Σ _j : ℕ,Σ _i : Fin q,K) (hp : p∈endpointGridPoints F G L q) :
    p.1≤L ∧ p.2.2∈endpointSharedCell F G p.1 p.2.1.val := by
  have h := Finset.mem_sigma.mp hp
  exact ⟨by have := Finset.mem_range.mp h.1; omega,(Finset.mem_sigma.mp h.2).2⟩

/- Filtered row sum on the genuine point set, with arbitrary weights. -/
omit [CharZero K] in
theorem endpointGridPoints_row {V : Type*} [AddCommMonoid V]
    (F G : RatFunc K) (L q k : ℕ) (hk : k ≤ L) (W : ℕ→Fin q→K→V) :
    ∑ p∈endpointGridPoints F G L q with p.1=k,W p.1 p.2.1 p.2.2 =
      ∑ i : Fin q,∑ a∈endpointSharedCell F G k i.val,W k i a := by
  rw [Finset.sum_filter,endpointGridPoints_sum F G L q (fun j i a=>if j=k then W j i a else 0)]
  unfold endpointSharedSum
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp only [ite_true]
  · intro j _ hne
    simp only [ite_eq_right hne,Finset.sum_const_zero]

/- The point-set representation has the exact cardinality and row
multiplicity bounds required by the scalar argument. -/
omit [CharZero K] in
theorem endpointGridPoints_arithmetic {F G : RatFunc K} {L q : ℕ}
    (D : EndpointGridData F G L q) :
    (endpointGridPoints F G L q).card=L*F.num.natDegree ∧
    (∀ p∈endpointGridPoints F G L q,0<endpointMultiplicity F p.1 p.2.2) ∧
    (∀ j : ℕ,j≤L →
      ∑ p∈endpointGridPoints F G L q with p.1=j,
        endpointMultiplicity F p.1 p.2.2 ≤ F.num.natDegree) := by
  refine ⟨?_ ,?_ ,?_⟩
  · rw [Finset.card_eq_sum_ones,endpointGridPoints_sum F G L q (fun _ _ _=>(1:ℕ))]
    exact D.shared_count
  · intro p hp
    exact D.multiplicity_pos _ _ _ (endpointGridPoints_mem F G L q p hp).2
  · intro j hj
    rw [endpointGridPoints_row F G L q j hj (fun k _ a=>endpointMultiplicity F k a)]
    have h := D.row_budget j
    omega

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRationalNode_cast
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRationalTrace_exists
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointSecondTrace_rational
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointAlternatingSum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointDifferenceTrace_rational
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGridPoints_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGridPoints_mem
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGridPoints_row
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGridPoints_arithmetic
