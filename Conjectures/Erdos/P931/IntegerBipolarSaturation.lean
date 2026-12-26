module
public import Conjectures.Erdos.P931.IntegerBipolarWindow

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

/-- The actual integer roundtrip square trace has saturated quadratic
coefficient. Symmetric outer/inner labels suffice; no stochastic
matrix powers or eigenvector assumptions are needed. The conclusion
retains pointwise equality on three genuine late fibres. -/
theorem integerBipolar_roundtrip_saturation
    (F G : RatFunc ℂ) (m d k l : ℕ) (hm : 0<m) (hd : 0<d) (hl : 3≤l)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d)
    (hFG : comparableFibreShare F G (comparableCentered k) (comparableCentered l))
    (hGF : comparableFibreShare G F (comparableCentered l) (comparableCentered k))
    (a b : ℝ) (ha0 : a≠0) (hb0 : b≠0)
    (ha : G.num.leadingCoeff=(a:ℂ)*F.num.leadingCoeff^d)
    (hb : G.num.coeff 0=(b:ℂ)*(F.num.coeff 0)^d) :
    ∃ P : ℂ[X], P.natDegree≤2*d ∧ a^2=b^2 ∧ P.coeff (2*d)=((a^2:ℝ):ℂ) ∧
      ∀ v : ℝ,(v=comparableOuter l ∨ v= -comparableOuter l ∨ v=comparableInner l) →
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
  let s := comparableOuter l
  let t := comparableInner l
  have hgap : 0<s^2-t^2 := comparableCentered_gap_pos l hl
  have hq (v : ℝ) : (R.eval (v:ℂ)).re = A*B*v^2+(R.coeff 1).re*v+(R.coeff 0).re := by
    rw [eval_eq_sum_range' (show R.natDegree<3 by omega)]
    simp [Finset.sum_range_succ,hRc',Complex.mul_re,Complex.add_re,← Complex.ofReal_pow]
    ring
  have hw := integerBipolar_roundtrip_window F G P R (comparableCentered k) (comparableCentered l)
    (t^2) (s^2) hFr hGr hF hG hFG hGF (comparableCentered_square_bounds l hl) hPe hRe
  obtain ⟨hs1,hs2,ht1,ht2⟩ := comparableCentered_extrema l hl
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
  rcases hv with rfl|rfl|rfl
  · simpa only [Complex.ofReal_pow] using hss.2.2.2 (s^2) (Or.inr rfl) hvs x hx
  · simpa only [Complex.ofReal_pow,Complex.ofReal_neg,neg_sq] using hns.2.2.2 (s^2) (Or.inr rfl) hvns x hx
  · simpa only [Complex.ofReal_pow] using htt.2.2.2 (t^2) (Or.inl rfl) hvt x hx

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_roundtrip_saturation
