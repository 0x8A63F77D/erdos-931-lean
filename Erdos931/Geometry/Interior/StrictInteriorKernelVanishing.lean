module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderCriterion

@[expose] public section

/-!
# Actual vanishing of the strict-weight interpolation kernel
No unique leading column is assumed; cancellation at a pole is allowed.
The same divisor budget gives zero for the entire evaluated kernel.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

/-- All supported columns satisfy the divisor's strict weight margin. -/
def strictKernelWeights (k l : ℕ) (m d : ℤ) (A B : ℕ)
    (s : Finset ι) (c : ι → Col n) : Prop :=
  ∀ i∈s,weight k l (c i) m d <
    (((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*m-((l:ℤ)*(B:ℤ))*d

theorem strictKernel_sameSlope (k l : ℕ) {M D m d : ℤ}
    (hM : 0<M) (hm : 0<m) (h : d*M=D*m)
    {A B : ℕ} {s : Finset ι} {c : ι → Col n}
    (hw : strictKernelWeights k l M D A B s c) :
    strictKernelWeights k l m d A B s c := by
  intro i hi
  have eq : weight k l (c i) m d*M = weight k l (c i) M D*m := by
    unfold weight
    linear_combination ((c i).v-((l:ℤ)-1)*(c i).s)*h
  apply lt_of_mul_lt_mul_right _ hM.le
  rw [eq,show ((((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*m-((l:ℤ)*(B:ℤ))*d)*M=
      ((((k:ℤ)-1)*(n:ℤ)-(k:ℤ)*(A:ℤ))*M-((l:ℤ)*(B:ℤ))*D)*m by
    linear_combination -((l:ℤ)*(B:ℤ))*h]
  exact mul_lt_mul_of_pos_right (hw i hi) hm

/-- The order of the full sum is bounded from below even if its
leading terms cancel, or every term has coefficient zero. -/
theorem strictKernel_poleBound (I J : Finset K) {X Y : LS K} {m d : ℤ}
    (hm : 0<m) (hd : 0<d) (hx : jetOrder (-m) X) (hy : jetOrder (-d) Y)
    (xc : X.coeff (-m)≠0) (yc : Y.coeff (-d)≠0)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (hw : strictKernelWeights I.card J.card m d A B s c) :
    jetOrder ((I.card:ℤ)*A*m+(J.card:ℤ)*B*d-n+1)
      (clearedEval s (fun i=>seriesConstant (w i)) c X Y (localLog I X) (localLog J Y)) := by
  obtain ⟨ho,oc⟩ := poleLog I hm hx xc
  obtain ⟨hp,pc⟩ := poleLog J hd hy yc
  unfold clearedEval
  apply orderSum
  intro i hi
  have h := (clearedLead I.card J.card (c i) hx hy ho hp xc yc oc pc).1
  have h' := jetOrder_mul (seriesConstant_order (w i)) h
  apply lower h'
  have hh := hw i hi
  linarith only [hh]

/-- Bound the order of a nonzero differential using any lower bound
for its transported Laurent expansion at infinity. -/
theorem strictKernel_infinityBound (ψ : RatFunc K) (hψ : ψ≠0) {r : ℤ}
    (h : jetOrder r (inverseJacobian^n * infRatAlg ψ)) :
    r ≤ infinityOrder ψ-2*n := by
  obtain ⟨a,b⟩ := infinityLead ψ hψ
  have u : jetOrder (-2) (inverseJacobian (K:=K)) := by
    intro t ht
    simp [inverseJacobian,ne_of_lt ht]
  have v : (inverseJacobian (K:=K)).coeff (-2)≠0 := by simp [inverseJacobian]
  obtain ⟨q,qc⟩ := polePowLeading _ u n
  have e := coeff_mul_at_bound q a
  rw [qc] at e
  have hne := e.trans_ne (mul_ne_zero (pow_ne_zero _ v) b)
  by_contra! hn
  apply hne
  apply h
  omega

/-- Every actual Taylor-kernel element whose columns have strictly
positive divisor margin vanishes after evaluation on the maps. -/
theorem strictKernel_vanishes [IsAlgClosed K] [DecidableEq K]
    (I J : Finset K) (F G : InfinityPoleMap K) (hp : F.poles=G.poles)
    (hj : (exceptional I J F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : TaylorOK I J A B s w c)
    (hw : strictKernelWeights I.card J.card F.M G.M A B s c) :
    coefficient I J F.map G.map s w c=0 := by
  let ψ := coefficient I J F.map G.map s w c
  by_contra nz
  have hM : 0<(F.M:ℤ) := by exact_mod_cast F.M_pos
  have hwinf := strictKernel_sameSlope I.card J.card hM (mapPositive F) hinf hw
  obtain ⟨hx,xc⟩ := infinityLead F.map (mapNe F)
  obtain ⟨hy,yc⟩ := infinityLead G.map (mapNe G)
  rw [mapInfinity] at hx xc hy yc
  have horder := strictKernel_poleBound I J (mapPositive F) (mapPositive G) hx hy xc yc A B s w c hwinf
  rw [← infinityTransport] at horder
  have hinf' := strictKernel_infinityBound ψ nz horder
  let T := finiteSupport ψ ∪ F.poles ∪ F.marks I ∪ G.marks J ∪ exceptional I J F G
  have u : F.poles ⊆ T := by unfold T; grind
  have v : G.poles ⊆ T := hp ▸ u
  have x : F.marks I ⊆ T := by unfold T; grind
  have y : G.marks J ⊆ T := by unfold T; grind
  have q : finiteSupport ψ ⊆ T := by unfold T; grind
  apply divisorContradiction ψ nz T q (fun a=>mult F I a) (fun a=>mult G J a)
    (fun a => pole F a) (fun a => pole G a) (fun a => if a ∈ exceptional I J F G then 1 else 0)
    I.card J.card A B n ((F.M:ℤ)-F.Q) ((G.M:ℤ)-G.Q) (by positivity)
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal F _ _ x,poleTotal F _ u]
    push_cast
    ring
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal G _ _ y,poleTotal G _ v]
    push_cast
    ring
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast le_trans (Finset.card_le_card (show T.filter (· ∈ exceptional I J F G) ⊆
      exceptional I J F G from fun _ h => (Finset.mem_filter.mp h).2)) hj
  · intro a _
    by_cases ha : a∈F.poles
    · have hb : a∈G.poles := hp ▸ ha
      have hm : 0<(pole F a:ℤ) := by exact_mod_cast (polePos F a).mpr ha
      have hd : 0<(pole G a:ℤ) := by exact_mod_cast (polePos G a).mpr hb
      have hwm := strictKernel_sameSlope I.card J.card hM hm (hfin a ha) hw
      obtain ⟨hX,xC⟩ := localExact a (mapNe F)
      obtain ⟨hY,yC⟩ := localExact a (mapNe G)
      rw [poleOrder F a ha] at hX xC
      rw [poleOrder G a hb] at hY yC
      have hL := strictKernel_poleBound I J hm hd hX hY xC yC A B s w c hwm
      have t : (I.card:ℤ)*A*pole F a+(J.card:ℤ)*B*pole G a-n+1≤finiteOrder ψ a := by
        apply localBound a nz
        rw [localCoefficient,localMarked,localMarked]
        exact hL
      have r : a∈exceptional I J F G := Finset.mem_union_left _ ha
      simp only [r,↓reduceIte,mul_one]
      nlinarith only [t,show (0:ℤ)≤A*(mult F I a:ℤ) by positivity,
        show (0:ℤ)≤B*(mult G J a:ℤ) by positivity]
    · have hb : a∉G.poles := hp ▸ ha
      rw [Nat.eq_zero_of_not_pos (mt (polePos F a).mp ha),
        Nat.eq_zero_of_not_pos (mt (polePos G a).mp hb)]
      simp only [Nat.cast_zero,mul_zero,zero_add,zero_sub,← neg_mul]
      exact finiteAway I J F G a ha hb A B _ _ _ ht nz
  · linarith only [hinf']

end
end Conjectures.Erdos.P931.GeneralFirstOrder
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.strictKernel_sameSlope
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.strictKernel_poleBound
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.strictKernel_infinityBound
#print axioms Conjectures.Erdos.P931.GeneralFirstOrder.strictKernel_vanishes
