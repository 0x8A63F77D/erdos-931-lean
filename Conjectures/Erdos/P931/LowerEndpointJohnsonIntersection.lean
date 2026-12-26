module
public import Conjectures.Erdos.P931.LowerEndpointJohnsonProjection
public import Conjectures.Erdos.P931.LowerEndpointLongTraceBounds
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Intersection polynomials on the genuine Johnson slice

The lower-degree inclusion indicators lie in the actual higher
indicator span by counting extensions. Falling-factorial polynomials
in the intersection size therefore lie in this span, and degree
reduction by the monic falling factorials proves the same for all
polynomials of bounded degree. The exact level cardinalities use
the bijection S ↔ (S ∩ S₀, S \ S₀).

Together with the genuine orthogonal projector and actual symmetric
trace bounds this derives the first inequality in (L1).
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
noncomputable section

/-- A literal filter on fixed-cardinality subsets has the same
cardinality as the corresponding filter of powersetCard. -/
theorem johnsonFilter_card (n r : ℕ) (s : Finset (Fin n))
    (P : Finset (Fin n)→Prop) [DecidablePred P] :
    ((Finset.univ : Finset (JohnsonSet n r)).filter (fun A=>A.val⊆s ∧ P A.val)).card =
      ((s.powersetCard r).filter P).card := by
  let e : JohnsonSet n r ↪ Finset (Fin n) := Function.Embedding.subtype _
  have hmap : (((Finset.univ : Finset (JohnsonSet n r)).filter
      (fun A=>A.val⊆s ∧ P A.val)).map e)=(s.powersetCard r).filter P := by
    ext A
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard]
    constructor
    · rintro ⟨B,⟨hs,hP⟩,rfl⟩
      exact ⟨⟨hs,johnsonSet_val_card B⟩,hP⟩
    · rintro ⟨⟨hs,hc⟩,hP⟩
      exact ⟨⟨A,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩,⟨hs,hP⟩,rfl⟩
  rw [← hmap,Finset.card_map]

/-- Sum of literal inclusion indicators equals the number of
included members, at each actual coordinate. -/
theorem johnsonIndicator_sum_eval (n L r : ℕ)
    (A : Finset (JohnsonSet n r)) (S : JohnsonSet n L) :
    (∑ B∈A,johnsonIndicator n L r B) S =
      ((A.filter (fun B=>B.val⊆S.val)).card:ℝ) := by
  change (EuclideanSpace.projₗ S) (∑ B∈A,johnsonIndicator n L r B)=_
  rw [map_sum]
  change (∑ B∈A,if B.val⊆S.val then (1:ℝ) else 0)=_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Every smaller inclusion indicator lies in the genuinely defined
r-indicator span, by summing extensions and dividing by their
nonzero binomial count. -/
theorem johnsonIndicator_lower_mem (n L r t : ℕ) (ht : t≤r) (hr : r≤L)
    (A : JohnsonSet n t) : johnsonIndicator n L t A∈johnsonSpan n L r := by
  let Bs := (Finset.univ : Finset (JohnsonSet n r)).filter (fun B=>A.val⊆B.val)
  let u := ∑ B∈Bs,johnsonIndicator n L r B
  have hu : u∈johnsonSpan n L r := by
    apply Submodule.sum_mem
    intro B _
    exact Submodule.subset_span ⟨B,rfl⟩
  let c : ℝ := Nat.choose (L-t) (r-t)
  have hc : c≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have heq : u=c • johnsonIndicator n L t A := by
    ext S
    rw [show u=∑ B∈Bs,johnsonIndicator n L r B by rfl,johnsonIndicator_sum_eval]
    change ((Bs.filter (fun B=>B.val⊆S.val)).card:ℝ)=
      c*(if A.val⊆S.val then (1:ℝ) else 0)
    have hf : Bs.filter (fun B=>B.val⊆S.val)=
        (Finset.univ : Finset (JohnsonSet n r)).filter (fun B=>B.val⊆S.val ∧ A.val⊆B.val) := by
      ext B
      simp [Bs,and_comm]
    rw [hf,johnsonFilter_card n r S.val (fun B=>A.val⊆B)]
    by_cases hAS : A.val⊆S.val
    · have hcount := Finset.card_filter_powersetCard_subset A.val S.val r hAS
        (by rw [johnsonSet_val_card]; exact ht)
      rw [hcount,johnsonSet_val_card,johnsonSet_val_card,ite_eq_left hAS,mul_one]
    · have hzero : (S.val.powersetCard r).filter (A.val⊆·)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        exact hAS ((Finset.mem_filter.mp hB).2.trans
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1)
      rw [hzero,Finset.card_empty,Nat.cast_zero,ite_eq_right hAS,mul_zero]
  have hm : c⁻¹ • u∈johnsonSpan n L r := Submodule.smul_mem _ _ hu
  rw [heq,smul_smul,inv_mul_cancel₀ hc,one_smul] at hm
  exact hm

/-- Intersection-size binomial polynomial as an actual vector. -/
def johnsonBinomialVector (n L t : ℕ) (S₀ : JohnsonSet n L) :
    EuclideanSpace ℝ (JohnsonSet n L) :=
  WithLp.toLp 2 (fun S=>(Nat.choose (S.val∩S₀.val).card t:ℝ))

/-- Count the t-subsets simultaneously in S and S₀. This proves
membership of the intersection binomial vector in the actual span. -/
theorem johnsonBinomial_mem (n L r t : ℕ) (ht : t≤r) (hr : r≤L)
    (S₀ : JohnsonSet n L) : johnsonBinomialVector n L t S₀∈johnsonSpan n L r := by
  let As := (Finset.univ : Finset (JohnsonSet n t)).filter (fun A=>A.val⊆S₀.val)
  let u := ∑ A∈As,johnsonIndicator n L t A
  have hu : u∈johnsonSpan n L r := by
    apply Submodule.sum_mem
    intro A _
    exact johnsonIndicator_lower_mem n L r t ht hr A
  have heq : u=johnsonBinomialVector n L t S₀ := by
    ext S
    rw [show u=∑ A∈As,johnsonIndicator n L t A by rfl,johnsonIndicator_sum_eval]
    change ((As.filter (fun A=>A.val⊆S.val)).card:ℝ)=
      (Nat.choose (S.val∩S₀.val).card t:ℝ)
    have hf : As.filter (fun A=>A.val⊆S.val)=
        (Finset.univ : Finset (JohnsonSet n t)).filter
          (fun A=>A.val⊆S.val∩S₀.val ∧ True) := by
      ext A
      simp [As,Finset.subset_inter_iff,and_comm]
    rw [hf,johnsonFilter_card n t (S.val∩S₀.val) (fun _=>True)]
    simp only [Finset.filter_true,Finset.card_powersetCard]
  rw [← heq]
  exact hu

/-- Evaluation of a real polynomial on all the actual intersection
sizes is a linear map into the real slice. -/
def johnsonEval {n L : ℕ} (S₀ : JohnsonSet n L) :
    ℝ[X] →ₗ[ℝ] EuclideanSpace ℝ (JohnsonSet n L) where
  toFun P := WithLp.toLp 2 (fun S=>P.eval ((S.val∩S₀.val).card:ℝ))
  map_add' P Q := by
    ext S
    change (P+Q).eval _=P.eval _+Q.eval _
    simp only [eval_add]
  map_smul' a P := by
    ext S
    change (a • P).eval _=a*P.eval _
    simp [eval_smul,smul_eq_mul]

theorem johnsonEval_apply {n L : ℕ} (S₀ S : JohnsonSet n L) (P : ℝ[X]) :
    johnsonEval S₀ P S=P.eval ((S.val∩S₀.val).card:ℝ) := rfl

theorem johnsonDescPochhammer_mem (n L r t : ℕ) (ht : t≤r) (hr : r≤L)
    (S₀ : JohnsonSet n L) :
    johnsonEval S₀ (descPochhammer ℝ t)∈johnsonSpan n L r := by
  have h := Submodule.smul_mem (johnsonSpan n L r) (t.factorial:ℝ)
    (johnsonBinomial_mem n L r t ht hr S₀)
  have heq : johnsonEval S₀ (descPochhammer ℝ t)=
      (t.factorial:ℝ) • johnsonBinomialVector n L t S₀ := by
    ext S
    change (descPochhammer ℝ t).eval ((S.val∩S₀.val).card:ℝ)=
      (t.factorial:ℝ)*(Nat.choose (S.val∩S₀.val).card t:ℝ)
    have hc := Nat.cast_choose_eq_descPochhammer_div (K:=ℝ) (S.val∩S₀.val).card t
    have hfac : (t.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_comm]
    exact ((eq_div_iff hfac).mp hc).symm
  rwa [heq]

/-- The falling factorials are monic of their respective degrees.
Subtracting the top one reduces degree, proving actual polynomial
membership, not assuming a spanning property. -/
theorem johnsonPolynomial_mem (n L r : ℕ) (hr : r≤L)
    (S₀ : JohnsonSet n L) (P : ℝ[X]) (hd : P.natDegree≤r) :
    johnsonEval S₀ P∈johnsonSpan n L r := by
  have hm : ∀ k : ℕ,k≤r → ∀ Q : ℝ[X],Q.natDegree≤k →
      johnsonEval S₀ Q∈johnsonSpan n L r := by
    intro k
    induction k with
    | zero =>
      intro hk Q hQ
      have hconst := eq_C_of_natDegree_eq_zero (show Q.natDegree=0 by omega)
      have heq : Q=(Q.coeff 0) • descPochhammer ℝ 0 := by
        rw [descPochhammer_zero,smul_eq_C_mul,mul_one]
        exact hconst
      rw [heq,map_smul]
      exact Submodule.smul_mem _ _ (johnsonDescPochhammer_mem n L r 0 hk hr S₀)
    | succ k ih =>
      intro hk Q hQ
      by_cases hsmall : Q.natDegree≤k
      · exact ih (by omega) Q hsmall
      have hdeg : Q.natDegree=k+1 := by omega
      have hQ0 : Q≠0 := by intro h; rw [h,natDegree_zero] at hdeg; omega
      let B := descPochhammer ℝ (k+1)
      let H := C Q.leadingCoeff*B
      let R := Q-H
      have hB : B.Monic := monic_descPochhammer _ _
      have hH0 : H≠0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ0)) hB.ne_zero
      have hH : H.natDegree=k+1 := by
        rw [show H=C Q.leadingCoeff*B by rfl,natDegree_C_mul (leadingCoeff_ne_zero.mpr hQ0)]
        exact descPochhammer_natDegree _ _
      have hdegrees : Q.degree=H.degree := by
        rw [degree_eq_natDegree hQ0,degree_eq_natDegree hH0,hdeg,hH]
      have hleading : Q.leadingCoeff=H.leadingCoeff := (hB.leadingCoeff_C_mul _).symm
      have hR : R.natDegree≤k := by
        have hh := degree_sub_lt_left hdegrees hQ0 hleading
        change R.degree<Q.degree at hh
        rw [degree_eq_natDegree hQ0,hdeg] at hh
        by_cases hR0 : R=0
        · simp [hR0]
        · have hh' := (natDegree_lt_iff_degree_lt hR0).mpr hh
          omega
      have hRm := ih (by omega) R hR
      have hHm : johnsonEval S₀ H∈johnsonSpan n L r := by
        rw [show H=Q.leadingCoeff • B by rw [smul_eq_C_mul],map_smul]
        exact Submodule.smul_mem _ _
          (johnsonDescPochhammer_mem n L r (k+1) hk hr S₀)
      have hsum := Submodule.add_mem (johnsonSpan n L r) hRm hHm
      rw [← map_add,show R+H=Q by exact sub_add_cancel _ _] at hsum
      exact hsum
  exact hm r le_rfl P hd

/-!
## Exact intersection-size distribution
-/

/-- Split an L-subset at the fixed L-subset S₀. The two pieces have
sizes j and L-j, and conversely their disjoint union is the original
subset. -/
def johnsonIntersectionEquiv (n L j : ℕ) (S₀ : JohnsonSet n L) (hj : j≤L) :
    {S : JohnsonSet n L // (S.val∩S₀.val).card=j} ≃
      ↥(S₀.val.powersetCard j) × ↥((Finset.univ \ S₀.val).powersetCard (L-j)) where
  toFun S := by
    have hc : (S.val.val\S₀.val).card=L-j := by
      have h := Finset.card_sdiff_add_card_inter S.val.val S₀.val
      rw [S.prop,johnsonSet_val_card] at h
      omega
    exact ⟨⟨S.val.val∩S₀.val,Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,S.prop⟩⟩,
      ⟨S.val.val\S₀.val,Finset.mem_powersetCard.mpr ⟨by
          intro a ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ha).2⟩,hc⟩⟩⟩
  invFun AB := by
    let A := AB.1.val
    let B := AB.2.val
    have hA := Finset.mem_powersetCard.mp AB.1.prop
    have hB := Finset.mem_powersetCard.mp AB.2.prop
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_sdiff.mp (hB.1 hb)).2 (hA.1 ha)
    have hc : (A∪B).card=L := by
      rw [Finset.card_union_of_disjoint hdis,hA.2,hB.2,Nat.add_sub_of_le hj]
    have hInt : (A∪B)∩S₀.val=A := by
      ext a
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨ha|hb,hs⟩
        · exact ha
        · exact ((Finset.mem_sdiff.mp (hB.1 hb)).2 hs).elim
      · intro ha
        exact ⟨Or.inl ha,hA.1 ha⟩
    exact ⟨⟨A∪B,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩,by
      change ((A∪B)∩S₀.val).card=j
      rw [hInt,hA.2]⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    change (S.val.val∩S₀.val)∪(S.val.val\S₀.val)=S.val.val
    ext a
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  right_inv AB := by
    have hA := Finset.mem_powersetCard.mp AB.1.prop
    have hB := Finset.mem_powersetCard.mp AB.2.prop
    apply Prod.ext
    · apply Subtype.ext
      change (AB.1.val∪AB.2.val)∩S₀.val=AB.1.val
      ext a
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨ha|hb,hs⟩
        · exact ha
        · exact ((Finset.mem_sdiff.mp (hB.1 hb)).2 hs).elim
      · intro ha
        exact ⟨Or.inl ha,hA.1 ha⟩
    · apply Subtype.ext
      change (AB.1.val∪AB.2.val)\S₀.val=AB.2.val
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · rintro ⟨ha|hb,hn⟩
        · exact (hn (hA.1 ha)).elim
        · exact hb
      · intro hb
        exact ⟨Or.inr hb,(Finset.mem_sdiff.mp (hB.1 hb)).2⟩

/-- The exact coefficient C(L,j)^2 in the L-subset slice of Fin(2L). -/
theorem johnsonIntersection_count (L j : ℕ) (S₀ : JohnsonSet (2*L) L) (hj : j≤L) :
    Fintype.card {S : JohnsonSet (2*L) L // (S.val∩S₀.val).card=j}=
      (Nat.choose L j)^2 := by
  have h := Fintype.card_congr (johnsonIntersectionEquiv (2*L) L j S₀ hj)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_powersetCard,johnsonSet_val_card,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    johnsonSet_val_card,show 2*L-L=L by omega,Nat.choose_symm hj,← pow_two] at h
  exact h

/-- Every polynomial evaluation mass is exactly the weighted
binomial-square sum, with no asymptotic approximation. -/
theorem johnsonIntersection_mass (L : ℕ) (S₀ : JohnsonSet (2*L) L) (P : ℝ[X]) :
    (∑ S : JohnsonSet (2*L) L,johnsonEval S₀ P S)=
      ∑ j∈Finset.range (L+1),(Nat.choose L j:ℝ)^2*P.eval (j:ℝ) := by
  have hmap : ∀ S∈(Finset.univ : Finset (JohnsonSet (2*L) L)),
      (S.val∩S₀.val).card∈Finset.range (L+1) := by
    intro S _
    have h : (S.val∩S₀.val).card≤S₀.val.card := Finset.card_le_card Finset.inter_subset_right
    rw [johnsonSet_val_card] at h
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun S=>johnsonEval S₀ P S)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤L := by have := Finset.mem_range.mp hj; omega
  have hcount := johnsonIntersection_count L j S₀ hj'
  rw [Fintype.card_subtype] at hcount
  calc
    _ = ∑ _S∈(Finset.univ.filter (fun S : JohnsonSet (2*L) L=>
        (S.val∩S₀.val).card=j)),P.eval (j:ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [johnsonEval_apply,(Finset.mem_filter.mp hS).2]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,hcount,Nat.cast_pow]

/-- The actual first inequality in (L1), from the true trace grid
and the now verified Johnson-slice estimate. The last exponential
estimate and its cutoff analysis are separate. -/
theorem endpointGrid_projection_ratio {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 3≤q) (hL : 0<L)
    (hM : 0<F.num.natDegree) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    (q:ℝ)/(4*(L:ℝ)*(lateZ q:ℝ))≤
      (Nat.choose (2*L) (2*L/q):ℝ)/(Nat.choose (2*L) L:ℝ) := by
  obtain ⟨T,hT,hEnds,hSym,hT0,hNodes,hMass⟩ :=
    endpointGrid_longTraceBounds d hq hL hM hD heq
  let r := 2*L/q
  have hq' : 0<q := by omega
  have hr : r≤L := by
    change 2*L/q≤L
    by_contra! hh
    have hh' := Nat.mul_lt_mul_of_pos_right hh hq'
    have hle := Nat.div_mul_le_self (2*L) q
    have hLq : 2*L≤L*q := by
      rw [Nat.mul_comm 2 L]
      exact Nat.mul_le_mul_left L (by omega)
    omega
  have hsub : ((Finset.univ : Finset (Fin (2*L))).powersetCard L).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,hs⟩ := hsub
  let S₀ : JohnsonSet (2*L) L := ⟨s,hs⟩
  let U := T.map (algebraMap ℚ ℝ)
  let f := johnsonEval S₀ U
  have hd : U.natDegree≤r := natDegree_map_le.trans hT
  have hf : f∈johnsonSpan (2*L) L r := johnsonPolynomial_mem _ _ _ hr S₀ U hd
  have hmap (j : ℕ) : U.eval (j:ℝ)=((T.eval (j:ℚ):ℚ):ℝ) := by
    change (T.map (algebraMap ℚ ℝ)).eval (j:ℝ)=_
    rw [← show (algebraMap ℚ ℝ) (j:ℚ)=(j:ℝ) by simp,eval_map_apply]
    exact congrArg (fun φ : ℚ→+*ℝ=>φ (T.eval (j:ℚ)))
      (show algebraMap ℚ ℝ=Rat.castHom ℝ from Subsingleton.elim _ _)
  have hfnon (S : JohnsonSet (2*L) L) : 0≤f S := by
    change 0≤johnsonEval S₀ U S
    rw [johnsonEval_apply,hmap]
    have hi : (S.val∩S₀.val).card≤L := by
      have hh : (S.val∩S₀.val).card≤S₀.val.card := Finset.card_le_card Finset.inter_subset_right
      rwa [johnsonSet_val_card] at hh
    simpa only [Rat.cast_zero] using (Rat.cast_le (K:=ℝ)).mpr (hNodes _ hi).1
  have hproj := johnsonProjection_mass_bound (2*L) L r f hf hfnon S₀
  have hf0 : f S₀=((T.eval 0:ℚ):ℝ) := by
    change johnsonEval S₀ U S₀=_
    rw [johnsonEval_apply,Finset.inter_self,johnsonSet_val_card,hmap,← hEnds]
  have hsum : (∑ S : JohnsonSet (2*L) L,f S)≤
      (G.num.natDegree:ℝ)*(lateZ q:ℝ) := by
    change (∑ S : JohnsonSet (2*L) L,johnsonEval S₀ U S)≤_
    rw [johnsonIntersection_mass]
    simp_rw [hmap]
    exact_mod_cast hMass
  let R : ℝ := (Nat.choose (2*L) r:ℝ)/(Nat.choose (2*L) L:ℝ)
  have hR : 0≤R := by unfold R; positivity
  change f S₀≤R*(∑ S : JohnsonSet (2*L) L,f S) at hproj
  rw [hf0] at hproj
  have hT0' : (F.num.natDegree:ℝ)/4≤((T.eval 0:ℚ):ℝ) := by
    have hh : ((((F.num.natDegree:ℚ)/4):ℚ):ℝ)≤((T.eval 0:ℚ):ℝ) :=
      (Rat.cast_le (K:=ℝ)).mpr hT0
    push_cast at hh
    exact hh
  have hbound := (hT0'.trans hproj).trans (mul_le_mul_of_nonneg_left hsum hR)
  have hZ : 0<lateZ q := by
    rw [lateZ,binom_eq_choose]
    exact Nat.choose_pos (by omega)
  have hL' : (0:ℝ)<(L:ℝ) := by exact_mod_cast hL
  have hD' : (0:ℝ)<(G.num.natDegree:ℝ) := by exact_mod_cast hD
  have hZ' : (0:ℝ)<(lateZ q:ℝ) := by exact_mod_cast hZ
  have heq' : (L:ℝ)*(F.num.natDegree:ℝ)=(q:ℝ)*(G.num.natDegree:ℝ) := by exact_mod_cast heq
  change (q:ℝ)/(4*(L:ℝ)*(lateZ q:ℝ))≤R
  apply (div_le_iff₀ (by positivity : 0<4*(L:ℝ)*(lateZ q:ℝ))).mpr
  have hmul :
      (q:ℝ)*(G.num.natDegree:ℝ)≤
        (R*(4*(L:ℝ)*(lateZ q:ℝ)))*(G.num.natDegree:ℝ) := by
    calc
      _ = (4*(L:ℝ))*((F.num.natDegree:ℝ)/4) := by rw [← heq']; ring
      _ ≤ (4*(L:ℝ))*(R*((G.num.natDegree:ℝ)*(lateZ q:ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  by_contra! hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hh hD')) hmul

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonFilter_card
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIndicator_sum_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIndicator_lower_mem
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonBinomial_mem
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonDescPochhammer_mem
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonPolynomial_mem
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIntersectionEquiv
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIntersection_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.johnsonIntersection_mass
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGrid_projection_ratio
