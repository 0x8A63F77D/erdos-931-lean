module
public import Conjectures.Erdos.P931.LowerEndpointFiberTraces
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Rational leading ratio from actual complete polynomial fibres

The characteristic-zero single-pole input for integer-jet-projective.md
§1 (reviewed mathematical source eab2b373).  No arithmetic field of
definition of F,G is assumed.  The finite marked sets below are the
actual root sets of the polynomial fibres in the chart with pole at
infinity.  One exceptional early point can spoil at most one label.

Use the already verified Newton-sum degree theorem to obtain the
*actual* trace.  Subtract c F^d from G; this has strictly lower degree,
so its trace has degree < d.  This proves the leading coefficient of
the trace without an analytic limit of inverse branches.  Rational
interpolation then descends that coefficient to Q.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.IntegerLeadingRational
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

/-- The unnormalized multiplicity-weighted trace on every finite
fibre, including ramification. The leading coefficient is M*c,
where c is the genuine leading ratio of the polynomial maps. -/
theorem actualIntegerSlopeTrace [IsAlgClosed K] (F G : K[X]) (d : ℕ)
    (hF : 0 < F.natDegree) (hd : 0 < d)
    (hdeg : G.natDegree = d * F.natDegree) :
    ∃ T : K[X], T.natDegree ≤ d ∧
      T.coeff d = (F.natDegree : K) *
        (G.leadingCoeff / F.leadingCoeff^d) ∧
      ∀ v : K, T.eval v = ((F - C v).roots.map fun a => G.eval a).sum := by
  classical
  have hFn : F ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hF
    omega
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hFn
  let c : K := G.leadingCoeff / F.leadingCoeff^d
  let B : K[X] := C c * F^d
  let H : K[X] := G-B
  have hB : B.natDegree ≤ d*F.natDegree :=
    (natDegree_C_mul_le _ _).trans natDegree_pow_le
  have hHle : H.natDegree ≤ d*F.natDegree := by
    simpa only [max_self] using natDegree_sub_le_of_le hdeg.le hB
  have hcoef : H.coeff (d*F.natDegree)=0 := by
    change (G-C c*F^d).coeff (d*F.natDegree)=0
    rw [coeff_sub,coeff_C_mul,coeff_pow_mul_natDegree,← hdeg,coeff_natDegree]
    change G.leadingCoeff-(G.leadingCoeff/F.leadingCoeff^d)*F.leadingCoeff^d=0
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hlc),sub_self]
  have hH : H.natDegree < d*F.natDegree := by
    apply lt_of_le_of_ne hHle
    intro he
    have hz : H.leadingCoeff=0 := by
      rw [← coeff_natDegree,he,hcoef]
    have hz' : H=0 := leadingCoeff_eq_zero.mp hz
    rw [hz',natDegree_zero] at he
    exact (Nat.ne_of_gt (Nat.mul_pos hd hF)) he.symm
  obtain ⟨U,hU,hUeval⟩ := actualFibreTrace_degree F H 0 hF
  have hUlt : U.natDegree < d := by
    have h1 : F.natDegree*U.natDegree ≤ H.natDegree := by
      simpa only [Nat.sub_zero] using hU
    by_contra h
    have h2 := Nat.mul_le_mul_left F.natDegree (Nat.le_of_not_gt h)
    rw [Nat.mul_comm F.natDegree d] at h2
    omega
  let T : K[X] := C ((F.natDegree:K)*c)*X^d + U
  have hTop : (C ((F.natDegree:K)*c)*X^d : K[X]).natDegree≤d :=
    natDegree_C_mul_X_pow_le _ _
  have hT : T.natDegree ≤ d := by
    simpa only [max_self] using natDegree_add_le_of_le hTop (Nat.le_of_lt hUlt)
  refine ⟨T,hT,?_ ,?_⟩
  · change (C ((F.natDegree:K)*c)*X^d+U).coeff d=(F.natDegree:K)*c
    rw [coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,
      coeff_eq_zero_of_natDegree_lt hUlt,add_zero]
  · intro v
    have hcard : (F-C v).roots.card=F.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree,natDegree_sub_C]
    have hl (a : K) (ha : a∈(F-C v).roots) :
        G.eval a=H.eval a+c*v^d := by
      have hv : F.eval a=v := (mem_roots_sub_C'.mp ha).2
      simp only [H,B,eval_sub,eval_mul,eval_C,eval_pow,hv]
      ring
    have hm : (F-C v).roots.map (fun a=>G.eval a) =
        (F-C v).roots.map (fun a=>H.eval a+c*v^d) :=
      Multiset.map_congr rfl hl
    have hu : U.eval v=((F-C v).roots.map fun a=>H.eval a).sum := by
      simpa only [actualFibreTrace,fibrePolynomial,pow_zero,mul_one] using hUeval v
    rw [hm,Multiset.sum_map_add]
    have hconst : ((F-C v).roots.map fun _=>c*v^d).sum =
        (F.natDegree:K)*(c*v^d) := by
      simp [hcard,nsmul_eq_mul]
    rw [hconst,← hu]
    simp only [T,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    ring

/-- If the values on every member (with repetitions) of an actual
root multiset are integral, then so is their sum. -/
theorem rootValueSum_int (G : K[X]) (s : Multiset K)
    (hs : ∀ a∈s, ∃ j : ℤ, G.eval a=(j : K)) :
    ∃ n : ℤ, (s.map fun a=>G.eval a).sum=(n : K) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨j,hj⟩ := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨n,hn⟩ := ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    refine ⟨j+n,?_⟩
    simp only [Multiset.map_cons,Multiset.sum_cons,hj,hn,Int.cast_add]

/-- Actual rational descent on arbitrary distinct integer nodes;
no choice of a rational coefficient field for the original
polynomial is assumed. -/
theorem polynomial_rational_from_integer_nodes [CharZero K]
    (T : K[X]) (S : Finset ℤ) (hT : T.natDegree < S.card)
    (hvals : ∀ i∈S, ∃ q : ℚ, T.eval (i:K)=algebraMap ℚ K q) :
    ∃ Q : ℚ[X], Q.map (algebraMap ℚ K)=T := by
  classical
  let vQ : ℤ→ℚ := fun i => (i:ℚ)
  let vK : ℤ→K := fun i => (i:K)
  let r : ℤ→ℚ := fun i =>
    if h : ∃ q : ℚ,T.eval (i:K)=algebraMap ℚ K q then h.choose else 0
  let Q := Lagrange.interpolate S vQ r
  have hr (i : ℤ) (hi : i∈S) : algebraMap ℚ K (r i)=T.eval (i:K) := by
    unfold r
    rw [dite_eq_left (hvals i hi)]
    exact (hvals i hi).choose_spec.symm
  have hQ : Set.InjOn vQ S := fun _ _ _ _ h => Int.cast_injective h
  have hK : Set.InjOn vK S := fun _ _ _ _ h => Int.cast_injective h
  have hdQ : Q.degree < S.card := Lagrange.degree_interpolate_lt r hQ
  have hdT : T.degree < S.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hT)
  refine ⟨Q,?_⟩
  apply eq_of_degrees_lt_of_eval_index_eq S hK (degree_map_le.trans_lt hdQ) hdT
  intro i hi
  have he : Q.eval (i:ℚ)=r i := Lagrange.eval_interpolate_at_node r hQ hi
  calc
    _ = algebraMap ℚ K (Q.eval (i:ℚ)) := by
      change (Q.map (algebraMap ℚ K)).eval (i:K) = algebraMap ℚ K (Q.eval (i:ℚ))
      rw [← show (algebraMap ℚ K) (i:ℚ)=(i:K) by simp,eval_map_apply]
    _ = algebraMap ℚ K (r i) := congrArg (algebraMap ℚ K) he
    _ = T.eval (i:K) := hr i hi

/-- Integer-label fibres are complete on S: every root there takes
an integral late label. This yields a *nonzero rational* ratio of
the leading coefficients, not merely that a formal coefficient is
integral or that the whole curve descends to Q. -/
theorem rational_leading_ratio_of_complete_fibres [IsAlgClosed K] [CharZero K]
    (F G : K[X]) (d : ℕ) (S : Finset ℤ)
    (hF : 0<F.natDegree) (hd : 0<d)
    (hdeg : G.natDegree=d*F.natDegree) (hS : d<S.card)
    (hcomplete : ∀ i∈S,∀ a∈(F-C (i:K)).roots,
      ∃ j : ℤ,G.eval a=(j:K)) :
    ∃ q : ℚ, q≠0 ∧ algebraMap ℚ K q=G.leadingCoeff/F.leadingCoeff^d := by
  obtain ⟨T,hT,hcoef,hEval⟩ := actualIntegerSlopeTrace F G d hF hd hdeg
  have hval (i : ℤ) (hi : i∈S) :
      ∃ q : ℚ,T.eval (i:K)=algebraMap ℚ K q := by
    rw [hEval]
    obtain ⟨n,hn⟩ := rootValueSum_int G (F-C (i:K)).roots (hcomplete i hi)
    refine ⟨(n:ℚ),?_⟩
    rw [hn,map_intCast]
  obtain ⟨Q,hMap⟩ := polynomial_rational_from_integer_nodes T S (hT.trans_lt hS) hval
  let q : ℚ := Q.coeff d/(F.natDegree:ℚ)
  have hM : (F.natDegree:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF)
  have hco : algebraMap ℚ K (Q.coeff d)=T.coeff d := by
    rw [← coeff_map,hMap]
  have hc : algebraMap ℚ K q=G.leadingCoeff/F.leadingCoeff^d := by
    change algebraMap ℚ K (Q.coeff d/(F.natDegree:ℚ))=G.leadingCoeff/F.leadingCoeff^d
    rw [map_div₀,map_natCast,hco,hcoef]
    exact (div_eq_iff hM).mpr (mul_comm _ _)
  have hFne : F≠0 := by
    intro h
    rw [h,natDegree_zero] at hF
    omega
  have hGpos : 0<G.natDegree := by
    rw [hdeg]
    exact Nat.mul_pos hd hF
  have hGne : G≠0 := by
    intro h
    rw [h,natDegree_zero] at hGpos
    omega
  have hnonzero : G.leadingCoeff/F.leadingCoeff^d ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hGne)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hFne))
  refine ⟨q,?_ ,hc⟩
  intro h
  rw [h,map_zero] at hc
  exact hnonzero hc.symm

section Marked

variable [DecidableEq K]

/-- Actual distinct finite marked points of a polynomial map with
the specified integer label set, regardless of multiplicities. -/
def integerMarks (F : K[X]) (I : Finset ℤ) : Finset K :=
  I.biUnion fun i => (F-C (i:K)).roots.toFinset

/-- One exceptional point on the early side can spoil at most one
early label. All other full fibres take actual prescribed late
integer values. -/
theorem enough_complete_fibres [CharZero K]
    (F G : K[X]) (I J : Finset ℤ) (d : ℕ)
    (hsize : d+1<I.card)
    (hbad : ((integerMarks F I) \ (integerMarks G J)).card≤1) :
    ∃ S : Finset ℤ, S⊆I ∧ d<S.card ∧
      ∀ i∈S,∀ a∈(F-C (i:K)).roots,∃ j : ℤ,G.eval a=(j:K) := by
  obtain ⟨a0,ha0⟩ := Finset.card_le_one_iff_subset_singleton.mp hbad
  have hroot (i : ℤ) (hi : i∈I) (a : K) (ha : a∈(F-C (i:K)).roots) :
      a=a0 ∨ ∃ j : ℤ,G.eval a=(j:K) := by
    have hm : a∈integerMarks F I :=
      Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr ha⟩
    by_cases hg : a∈integerMarks G J
    · obtain ⟨j,_hj,hj'⟩ := Finset.mem_biUnion.mp hg
      exact Or.inr ⟨j,(mem_roots_sub_C'.mp (Multiset.mem_toFinset.mp hj')).2⟩
    · exact Or.inl (Finset.mem_singleton.mp (ha0 (Finset.mem_sdiff.mpr ⟨hm,hg⟩)))
  by_cases h : ∃ i∈I,(i:K)=F.eval a0
  · obtain ⟨i,hi,hie⟩ := h
    refine ⟨I.erase i,Finset.erase_subset _ _,?_ ,?_⟩
    · rw [Finset.card_erase_of_mem hi]
      omega
    · intro j hj a ha
      rcases hroot j (Finset.mem_erase.mp hj).2 a ha with ha'|he
      · have heq : (j:K)=(i:K) := calc
          _ = F.eval a := (mem_roots_sub_C'.mp ha).2.symm
          _ = F.eval a0 := congrArg F.eval ha'
          _ = _ := hie.symm
        exact False.elim ((Finset.mem_erase.mp hj).1 (Int.cast_injective heq))
      · exact he
  · refine ⟨I,(fun _ ha => ha),by omega,?_⟩
    intro i hi a ha
    rcases hroot i hi a ha with ha'|he
    · exact False.elim (h ⟨i,hi,((mem_roots_sub_C'.mp ha).2.symm).trans
        (congrArg F.eval ha')⟩)
    · exact he

/-- Main single-pole interface: a degree-d integral slope and at
most one actual early-side exclusive marked point force the common
top-weight variable c into Q×. The symmetric-difference condition
used in the final proof is stronger than the one-sided bound here. -/
theorem rational_leading_ratio_one_hole [IsAlgClosed K] [CharZero K]
    (F G : K[X]) (I J : Finset ℤ) (d : ℕ)
    (hF : 0<F.natDegree) (hd : 0<d)
    (hdeg : G.natDegree=d*F.natDegree) (hsize : d+1<I.card)
    (hbad : ((integerMarks F I) \ (integerMarks G J)).card≤1) :
    ∃ q : ℚ,q≠0 ∧ algebraMap ℚ K q=G.leadingCoeff/F.leadingCoeff^d := by
  obtain ⟨S,_hSI,hS,hcomplete⟩ := enough_complete_fibres F G I J d hsize hbad
  exact rational_leading_ratio_of_complete_fibres F G d S hF hd hdeg hS hcomplete

end Marked
end
end Conjectures.Erdos.P931.IntegerLeadingRational

#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.actualIntegerSlopeTrace
#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.rootValueSum_int
#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.polynomial_rational_from_integer_nodes
#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.rational_leading_ratio_of_complete_fibres
#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.enough_complete_fibres
#print axioms Conjectures.Erdos.P931.IntegerLeadingRational.rational_leading_ratio_one_hole
