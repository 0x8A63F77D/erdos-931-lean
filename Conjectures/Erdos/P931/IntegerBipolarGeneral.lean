module
public import Conjectures.Erdos.P931.IntegerBipolarPrimitive

/-! The primitive bipolar square relation needs only arbitrary
symmetric selected late extrema and complete sharing of real grids.
In particular it is invariant under the normalization of the
centered grid by the common step-two convention. -/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

theorem integerBipolar_roundtrip_saturation_extrema
    (F G : RatFunc ℂ) (m d : ℕ) (hm : 0<m) (hd : 0<d)
    (S T : Finset ℝ) (s t : ℝ) (hgap : 0<s^2-t^2)
    (hT : ∀ v∈T,t^2≤v^2 ∧ v^2≤s^2)
    (hsel : s∈T ∧ -s∈T ∧ t∈T ∧ -t∈T)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d)
    (hFG : comparableFibreShare F G S T)
    (hGF : comparableFibreShare G F T S)
    (a b : ℝ) (ha0 : a≠0) (hb0 : b≠0)
    (ha : G.num.leadingCoeff=(a:ℂ)*F.num.leadingCoeff^d)
    (hb : G.num.coeff 0=(b:ℂ)*(F.num.coeff 0)^d) :
    ∃ P : ℂ[X], P.natDegree≤2*d ∧ a^2=b^2 ∧ P.coeff (2*d)=((a^2:ℝ):ℂ) ∧
      ∀ v : ℝ,(v=s ∨ v= -s ∨ v=t) →
        ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,P.eval (normalizedMapAt F x)=(v:ℂ)^2 := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by rw [hGM,hGQ]; nlinarith
  have hFn : F.num≠0 := by intro h; rw [h,natDegree_zero] at hFM; omega
  have hFl := leadingCoeff_ne_zero.mpr hFn
  have hFc := ratFunc_num_constant_ne_zero F hFr (by omega)
  have haC : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha0
  have hbC : (b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hb0
  obtain ⟨P,R,hP,hR,hPc,hRc,hPe,hRe⟩ := integerBipolar_roundtrip F G m d hm hd hFr hGr hFM hGM hFQ hGQ
  let A := (a^2+b^2)/2
  let B := (a⁻¹^2+b⁻¹^2)/2
  have hA : 0<A := by dsimp [A]; positivity
  have hPc' : P.coeff (2*d)=(A:ℂ) := by
    rw [hPc,ha,hb,mul_div_cancel_right₀ _ (pow_ne_zero _ hFl),mul_div_cancel_right₀ _ (pow_ne_zero _ hFc)]
    simp [A]
  have hRc' : R.coeff 2=((A*B:ℝ):ℂ) := by
    rw [hRc,hPc',ha,hb]
    simp only [B,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat]
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    simp only [Nat.mul_comm d 2]
    field_simp [hFl,hFc,haC,hbC]
  have hq (v : ℝ) : (R.eval (v:ℂ)).re = A*B*v^2+(R.coeff 1).re*v+(R.coeff 0).re := by
    rw [eval_eq_sum_range' (show R.natDegree<3 by omega)]
    simp [Finset.sum_range_succ,hRc',Complex.mul_re,Complex.add_re,← Complex.ofReal_pow]
    ring
  have hw := integerBipolar_roundtrip_window F G P R S T
    (t^2) (s^2) hFr hGr hF hG hFG hGF hT hPe hRe
  obtain ⟨hs1,hs2,ht1,ht2⟩ := hsel
  have hss := hw s hs1
  have hns := hw (-s) hs2
  have htt := hw t ht1
  have hnt := hw (-t) ht2
  have hdiff : (R.eval (s:ℂ)).re+(R.eval ((-s:ℝ):ℂ)).re-
      (R.eval (t:ℂ)).re-(R.eval ((-t:ℝ):ℂ)).re=A*B*(s^2-t^2)*2 := by
    simp only [hq]
    ring
  have hAB : A*B≤1 := by
    apply le_of_mul_le_mul_right _ hgap
    linarith only [hdiff,hss.2.2.1,hns.2.2.1,htt.2.1,hnt.2.1]
  obtain ⟨heq,_⟩ := comparableSquare_coefficients_saturated a b A 1 ha0 hb0 hA
    (by norm_num) (by change A*1≤A; simp) (by change B*A≤1; rwa [mul_comm])
  have hAeq : A=a^2 := by dsimp only [A]; rw [← heq]; ring
  have hABeq : A*B=1 := by
    have hinv : a⁻¹^2=b⁻¹^2 := by rw [inv_pow,inv_pow,heq]
    rw [hAeq]
    dsimp only [B]
    rw [← hinv]
    field_simp [ha0]
    ring
  rw [hABeq,one_mul] at hdiff
  have hv1 : (R.eval (s:ℂ)).re=s^2 := by
    linarith only [hdiff,hss.2.2.1,hns.2.2.1,htt.2.1,hnt.2.1]
  have hv2 : (R.eval ((-s:ℝ):ℂ)).re=s^2 := by
    linarith only [hdiff,hss.2.2.1,hns.2.2.1,htt.2.1,hnt.2.1]
  have hv3 : (R.eval (t:ℂ)).re=t^2 := by
    linarith only [hdiff,hss.2.2.1,hns.2.2.1,htt.2.1,hnt.2.1]
  have hvs : R.eval (s:ℂ)=((s^2:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hv1
    · simpa only [Complex.ofReal_im] using hss.1
  have hvns : R.eval ((-s:ℝ):ℂ)=((s^2:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hv2
    · simpa only [Complex.ofReal_im] using hns.1
  have hvt : R.eval (t:ℂ)=((t^2:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hv3
    · simpa only [Complex.ofReal_im] using htt.1
  refine ⟨P,hP,heq,by rw [hPc',hAeq],?_⟩
  intro v hv x hx
  rcases hv with hv|hv|hv
  · subst v
    simpa only [Complex.ofReal_pow] using hss.2.2.2 (s^2) (Or.inr rfl) hvs x hx
  · subst v
    simpa only [Complex.ofReal_pow,Complex.ofReal_neg,neg_sq] using hns.2.2.2 (s^2) (Or.inr rfl) hvns x hx
  · subst v
    simpa only [Complex.ofReal_pow] using htt.2.2.2 (t^2) (Or.inl rfl) hvt x hx


theorem integerBipolar_numerator_identity_extrema
    (F G : RatFunc ℂ) (P : ℂ[X]) (m d : ℕ)
    (hm : 0<m) (hd : 0<d)
    (s t : ℝ) (hs : 0<s) (ht : 0≤t) (hst : t<s)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d)
    (hP : P.natDegree≤2*d)
    (a : ℝ) (ha : G.num.leadingCoeff=(a:ℂ)*F.num.leadingCoeff^d)
    (hPc : P.coeff (2*d)=((a^2:ℝ):ℂ))
    (hpoint : ∀ v : ℝ,(v=s ∨ v= -s ∨ v=t) →
        ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,P.eval (normalizedMapAt F x)=(v:ℂ)^2) :
    integerHomogenized P F.num m (2*d)=G.num^2 := by
  classical
  let q := 2*d
  let N := integerHomogenized P F.num m q-G.num^2
  have hFden : F.denom=X^m := by rw [ratFunc_denom_eq_X_pow F hFr,hFQ]
  have hGden : G.denom=X^(m*d) := by rw [ratFunc_denom_eq_X_pow G hGr,hGQ]
  have hG : G.denom.natDegree<G.num.natDegree := by rw [hGQ,hGM]; nlinarith
  have hNdeg : N.natDegree≤2*G.num.natDegree := by
    change (integerHomogenized P F.num m q-G.num^2).natDegree≤2*G.num.natDegree
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (integerHomogenized_degree P F.num m q hFM).trans
      rw [hGM]; dsimp [q]; ring_nf; exact le_rfl
    · exact natDegree_pow_le
  have hNc : N.coeff (2*G.num.natDegree)=0 := by
    dsimp only [N]
    rw [coeff_sub,coeff_pow_mul_natDegree,show 2*G.num.natDegree=2*m*q by rw [hGM]; dsimp [q]; ring,
        integerHomogenized_top P F.num m q hm hFM]
    change P.coeff (2*d)*F.num.leadingCoeff^(2*d)-G.num.leadingCoeff^2=0
    rw [hPc,ha,mul_pow,← pow_mul,Complex.ofReal_pow,show d*2=2*d by omega]
    ring
  let H : InfinityPoleMap ℂ := ⟨G,hG⟩
  let V : Finset ℂ := {(s:ℂ),((-s:ℝ):ℂ),(t:ℂ)}
  have hsr : (s:ℂ)≠((-s:ℝ):ℂ) := by exact_mod_cast (show s≠ -s by linarith)
  have hst' : (s:ℂ)≠(t:ℂ) := by exact_mod_cast hst.ne'
  have hnt' : ((-s:ℝ):ℂ)≠(t:ℂ) := by exact_mod_cast (show -s≠t by linarith)
  have hVc : V.card=3 := by
    dsimp only [V]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hsr,hst'⟩),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hnt'),Finset.card_singleton]
  have hcard : 4*(m*d)≤(H.marks V).card :=
    comparableDoublePole_three_fibres G (m*d) (Nat.mul_pos hm hd) hGr
      (by rw [hGM]; ring) hGQ V hVc
  have hvan (x : ℂ) (hx : x∈H.marks V) : N.eval x=0 := by
    obtain ⟨v,hv,hxr⟩ := Finset.mem_biUnion.mp hx
    have hxroot := Multiset.mem_toFinset.mp hxr
    have hz := (mem_roots (H.fiberPoly_ne_zero v)).mp hxroot
    have hdne := H.fiber_eval_denom_ne_zero v x hz
    change G.denom.eval x≠0 at hdne
    have hxne : x≠0 := by
      intro hx0
      apply hdne
      simp [hGden,hx0,(Nat.mul_pos hm hd).ne']
    have hGval : G.num.eval x=v*x^(m*d) := by
      simpa [InfinityPoleMap.fiberPoly,H,IsRoot,hGden,sub_eq_zero] using hz
    have hv' : v=(s:ℂ) ∨ v=((-s:ℝ):ℂ) ∨ v=(t:ℂ) := by simpa [V] using hv
    have hPval : P.eval (normalizedMapAt F x)=v^2 := by
      rcases hv' with rfl|rfl|rfl
      · exact hpoint s (Or.inl rfl) x hxroot
      · exact hpoint (-s) (Or.inr (Or.inl rfl)) x hxroot
      · exact hpoint t (Or.inr (Or.inr rfl)) x hxroot
    dsimp only [N]
    rw [eval_sub,integerHomogenized_eval P F.num m q hP x hxne,eval_pow,hGval]
    change P.eval (F.num.eval x/x^m)*x^(m*q)-(v*x^(m*d))^2=0
    rw [show F.num.eval x/x^m=normalizedMapAt F x by rw [normalizedMapAt,hFden,eval_pow,eval_X],hPval,mul_pow,← pow_mul]
    have he : m*q=m*d*2 := by dsimp [q]; ring
    rw [he,sub_self]
  have hzero : N=0 := by
    by_contra hn
    have hlt : N.natDegree<2*G.num.natDegree := by
      by_contra! hle
      have he := le_antisymm hNdeg hle
      rw [← he,coeff_natDegree] at hNc
      exact (leadingCoeff_ne_zero.mpr hn) hNc
    have hsub : H.marks V ⊆ N.roots.toFinset := fun x hx=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hvan x hx))
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' N))
    rw [hGM,show 2*(2*m*d)=4*(m*d) by ring] at hlt
    omega
  exact sub_eq_zero.mp hzero

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_roundtrip_saturation_extrema
#print axioms Conjectures.Erdos.P931.integerBipolar_numerator_identity_extrema
