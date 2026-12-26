module
public import Conjectures.Erdos.P931.FiberTraceLeading
public import Conjectures.Erdos.P931.LowerEndpointLaurentEval

/-! Exact top coefficient of actual polynomial and two-pole Laurent
traces, including all finite ramification multiplicities. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem actualFibreTrace_coeff [DecidableEq K] (p U : K[X]) (d r : ℕ)
    (hp : d<p.natDegree) (hr : 0<r)
    (hU : U.natDegree≤(p.natDegree-d)*r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r = U.coeff ((p.natDegree-d)*r) *
        ((p.natDegree-d:ℕ):K)*p.leadingCoeff⁻¹^r ∧
      ∀ v, T.eval v=actualFibreTrace p d U v := by
  classical
  let m := p.natDegree-d
  have hm : 0<m := by dsimp [m]; omega
  let T : K[X] := ∑ n∈Finset.range (U.natDegree+1), C (U.coeff n)*tracePoly p d hp n
  refine ⟨T,?_ ,?_ ,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro n hn
    apply (natDegree_C_mul_le _ _).trans
    have hd := tracePoly_degree p d hp n
    change m*(tracePoly p d hp n).natDegree≤n at hd
    have hb : n≤m*r := (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans (by exact hU)
    exact Nat.le_of_mul_le_mul_left (hd.trans hb) hm
  · unfold T
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
    rw [Finset.sum_eq_single (m*r)]
    · rw [tracePoly_weighted_coeff p d hp r hr]
      ring
    · intro n hn hne
      have hb : n<m*r := lt_of_le_of_ne ((Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hU) hne
      rw [coeff_eq_zero_of_natDegree_lt (tracePoly_degree_lt p d hp n r hb),mul_zero]
    · intro hn
      have hu : U.natDegree<m*r := by
        have ht : ¬m*r<U.natDegree+1 := fun h => hn (Finset.mem_range.mpr h)
        omega
      rw [coeff_eq_zero_of_natDegree_lt hu,zero_mul]
  · intro v
    unfold T actualFibreTrace
    simp only [eval_finsetSum,eval_mul,eval_C,tracePoly_eval]
    simp_rw [eval_eq_sum_range (p:=U)]
    rw [Multiset.sum_map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Multiset.sum_map_mul_left]
    rfl

theorem actualLaurentTrace_coeff [DecidableEq K] (p U V : K[X]) (d r : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree) (hr : 0<r)
    (hU : U.natDegree≤(p.natDegree-d)*r) (hV : V.natDegree≤d*r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r = U.coeff ((p.natDegree-d)*r) *
        ((p.natDegree-d:ℕ):K)*p.leadingCoeff⁻¹^r +
        V.coeff (d*r)*(d:K)*(p.coeff 0)⁻¹^r ∧
      ∀ v, T.eval v=actualLaurentTrace p d U V v := by
  have hrev := reverse_degree_of_constant p h0
  have hh : p.natDegree-d<p.reverse.natDegree := by rw [hrev]; omega
  have hs : p.reverse.natDegree-(p.natDegree-d)=d := by rw [hrev]; omega
  have hlead : p.reverse.leadingCoeff=p.coeff 0 := by
    rw [leadingCoeff, hrev, coeff_reverse]
    rw [revAt_le le_rfl,Nat.sub_self]
  obtain ⟨Tu,hu,hcu,heU⟩ := actualFibreTrace_coeff p U d r hp hr hU
  obtain ⟨Tv,hv,hcv,heV⟩ := actualFibreTrace_coeff p.reverse V (p.natDegree-d) r hh hr
    (by rw [hs]; exact hV)
  refine ⟨Tu+Tv,(natDegree_add_le Tu Tv).trans (max_le hu hv),?_ ,?_⟩
  · rw [coeff_add,hcu,hcv,hs,hlead]
  · intro v
    rw [eval_add,heU,heV,actualFibreTrace,actualFibreTrace,reciprocal_fibre_roots p d h0 hd hp v,
      Multiset.map_map,actualLaurentTrace,Multiset.sum_map_add]
    rfl

omit [IsAlgClosed K] in
theorem laurentPositive_coeff (P : K[X]) (e j : ℕ) :
    (laurentPositive P e).coeff j=P.coeff (e+j) := by
  unfold laurentPositive
  rw [finsetSum_coeff,Finset.sum_eq_single (e+j)]
  · rw [ite_eq_left (by omega : e≤e+j),coeff_C_mul_X_pow,
      ite_eq_left (by omega : j=e+j-e)]
  · intro a ha hne
    by_cases h : e≤a
    · rw [ite_eq_left h,coeff_C_mul_X_pow,ite_eq_right (by omega : j≠a-e)]
    · rw [ite_eq_right h,coeff_zero]
  · intro hn
    have h : P.natDegree<e+j := by
      have hh : ¬e+j<P.natDegree+1 := fun h=>hn (Finset.mem_range.mpr h)
      omega
    rw [ite_eq_left (by omega : e≤e+j),coeff_C_mul_X_pow,
      ite_eq_left (by omega : j=e+j-e),coeff_eq_zero_of_natDegree_lt h]

omit [IsAlgClosed K] in
theorem laurentNegative_coeff_top (P : K[X]) (e : ℕ) (he : 0<e) :
    (laurentNegative P e).coeff e=P.coeff 0 := by
  unfold laurentNegative
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left he,Nat.sub_zero,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro a ha hne
    by_cases h : a<e
    · rw [ite_eq_left h,coeff_C_mul_X_pow,ite_eq_right (by omega : e≠e-a)]
    · rw [ite_eq_right h,coeff_zero]

/-- At an integral local pole ratio r, the actual fraction N/t^(d*r)
has trace of degree at most r, with top coefficient given by its two
true extreme Laurent coefficients. This applies even if an extreme
coefficient cancels. -/
theorem actualFractionTrace_coeff [DecidableEq K] (p N : K[X]) (d r : ℕ)
    (h0 : p.coeff 0≠0) (hd : 0<d) (hp : d<p.natDegree) (hr : 0<r)
    (hN : N.natDegree≤p.natDegree*r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r = N.coeff (p.natDegree*r) *
        ((p.natDegree-d:ℕ):K)*p.leadingCoeff⁻¹^r +
        N.coeff 0*(d:K)*(p.coeff 0)⁻¹^r ∧
      ∀ v, T.eval v =
        ∑ a∈(fibrePolynomial p d v).roots.toFinset,
          (rootMultiplicity a (fibrePolynomial p d v):K)*(N.eval a/a^(d*r)) := by
  let e := d*r
  have he : 0<e := Nat.mul_pos hd hr
  have hsplit : e+(p.natDegree-d)*r=p.natDegree*r := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hp.le]
  let U := laurentPositive N e
  let V := laurentNegative N e
  have hu : U.natDegree≤(p.natDegree-d)*r := by
    apply (laurentPositive_degree N e).trans
    omega
  have hv : V.natDegree≤d*r := laurentNegative_degree N e
  obtain ⟨T,hT,hc,hE⟩ := actualLaurentTrace_coeff p U V d r h0 hd hp hr hu hv
  refine ⟨T,hT,?_ ,?_⟩
  · rw [hc,show U=laurentPositive N e by rfl,laurentPositive_coeff,hsplit,
      show V=laurentNegative N e by rfl,laurentNegative_coeff_top N e he]
  · intro v
    rw [hE,actualLaurentTrace_eq_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hn : a≠0 := fibre_root_nonzero p d h0 hd v a (Multiset.mem_toFinset.mp ha)
    rw [laurentSplit_eval N e a hn]

/-- Actual reduced RatFunc version encompassing a polynomial map and
a normalized double-pole map. The coefficient formula is weighted by
the two true pole orders, and holds for any r≥1. -/
theorem actualRatFuncTrace_coeff [DecidableEq K] (F : RatFunc K) (N : K[X]) (r : ℕ)
    (hroots : ∀ a∈F.denom.roots,a=0)
    (hp : F.denom.natDegree<F.num.natDegree) (hr : 0<r)
    (hN : N.natDegree≤F.num.natDegree*r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r = N.coeff (F.num.natDegree*r) *
        ((F.num.natDegree-F.denom.natDegree:ℕ):K)*F.num.leadingCoeff⁻¹^r +
        N.coeff 0*(F.denom.natDegree:K)*(F.num.coeff 0)⁻¹^r ∧
      ∀ v, T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
            (N.eval a/a^(F.denom.natDegree*r)) := by
  let d := F.denom.natDegree
  have hden : F.denom=X^d := ratFunc_denom_eq_X_pow F hroots
  by_cases hd : d=0
  · obtain ⟨T,hT,hc,hE⟩ := actualFibreTrace_coeff F.num N 0 r
      (by omega) hr (by simpa only [Nat.sub_zero] using hN)
    refine ⟨T,hT,?_ ,?_⟩
    · rw [hc]
      change _ = _ * ((F.num.natDegree-d:ℕ):K)*_+_*(d:K)*_
      rw [hd]
      simp
    · intro v
      rw [hE,actualFibreTrace_eq_sum,hden,natDegree_X_pow]
      change _ = ∑ a∈(F.num-C v*X^d).roots.toFinset,
        (rootMultiplicity a (F.num-C v*X^d):K)*(N.eval a/a^(d*r))
      rw [hd]
      simp [fibrePolynomial]
  · obtain ⟨T,hT,hc,hE⟩ := actualFractionTrace_coeff F.num N d r
      (ratFunc_num_constant_ne_zero F hroots (Nat.pos_of_ne_zero hd))
      (Nat.pos_of_ne_zero hd) hp hr hN
    refine ⟨T,hT,hc,?_⟩
    intro v
    rw [hE,hden,natDegree_X_pow]
    rfl

/-- Exact coefficient for a second map's kth power when the global
degree ratio is integral after multiplication by k. The normalized
pole modes guarantee the matching finite-pole exponent. -/
theorem actualMapPowerTrace_coeff [DecidableEq K] (F G : RatFunc K) (k r : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : F.num.natDegree*r=G.num.natDegree*k) (hr : 0<r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r = G.num.leadingCoeff^k *
        ((F.num.natDegree-F.denom.natDegree:ℕ):K)*F.num.leadingCoeff⁻¹^r +
        (G.num.coeff 0)^k*(F.denom.natDegree:K)*(F.num.coeff 0)⁻¹^r ∧
      ∀ v, T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
            (G.num.eval a/G.denom.eval a)^k := by
  have hden : F.denom.natDegree*r=G.denom.natDegree*k := by
    rcases hmode with ⟨hf,hg⟩|⟨hf,hg⟩
    · rw [hf,hg,zero_mul,zero_mul]
    · rw [hf,hg,mul_assoc,mul_assoc] at hdeg
      omega
  have hG0 : G.num≠0 := by intro h; rw [h,natDegree_zero] at hG; omega
  have hNp : (G.num^k).natDegree=F.num.natDegree*r := by
    rw [natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hG0)),hdeg,Nat.mul_comm]
  obtain ⟨T,hT,hc,hE⟩ := actualRatFuncTrace_coeff F (G.num^k) r hFroots hF hr hNp.le
  refine ⟨T,hT,?_ ,?_⟩
  · have h0 : (G.num^k).coeff 0=(G.num.coeff 0)^k := by
      simpa only [← coeff_zero_eq_eval_zero] using (eval_pow (x:=(0:K)) (p:=G.num) (n:=k))
    rw [hc,← hNp,coeff_natDegree,leadingCoeff_pow,h0]
  · intro v
    rw [hE,hden,ratFunc_denom_eq_X_pow G hGroots]
    apply Finset.sum_congr rfl
    intro a ha
    rw [eval_pow,eval_pow,eval_X,natDegree_X_pow,div_pow,← pow_mul]

/-- Actual integral-ratio Euler trace, including the reversed sign
of the zero-pole Euler coefficient. -/
theorem actualEulerLinearTrace_coeff [CharZero K] [DecidableEq K]
    (F G : RatFunc K) (c : K) (r : ℕ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : F.num.natDegree*r=G.num.natDegree) (hr : 0<r) :
    ∃ T : K[X], T.natDegree≤r ∧
      T.coeff r =
        (c*((G.num.natDegree-G.denom.natDegree:ℕ):K)*G.num.leadingCoeff) *
        ((F.num.natDegree-F.denom.natDegree:ℕ):K)*F.num.leadingCoeff⁻¹^r +
        (-(c*(G.denom.natDegree:K)*G.num.coeff 0)) *
        (F.denom.natDegree:K)*(F.num.coeff 0)⁻¹^r ∧
      ∀ v, T.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*
            (c*endpointEulerAt G a) := by
  have hden : F.denom.natDegree*r=G.denom.natDegree := by
    rcases hmode with ⟨hf,hg⟩|⟨hf,hg⟩
    · rw [hf,hg,zero_mul]
    · rw [hf,hg,mul_assoc] at hdeg
      omega
  let N := C c*endpointEuler G.num G.denom.natDegree
  have hN : N.natDegree≤F.num.natDegree*r := by
    apply (natDegree_C_mul_le _ _).trans
    rw [endpointEuler_degree _ _ hG,hdeg]
  obtain ⟨T,hT,hc,hE⟩ := actualRatFuncTrace_coeff F N r hFroots hF hr hN
  refine ⟨T,hT,?_ ,?_⟩
  · rw [hc,hdeg]
    simp only [N,coeff_C_mul,endpointEuler_coeff,coeff_natDegree,Nat.cast_zero,zero_sub,
      Nat.cast_sub hG.le]
    ring
  · intro v
    rw [hE,hden]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [N,eval_mul,eval_C,endpointEulerAt,mul_div_assoc]

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFibreTrace_coeff
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualLaurentTrace_coeff

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFractionTrace_coeff

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFuncTrace_coeff

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualMapPowerTrace_coeff

#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEulerLinearTrace_coeff
