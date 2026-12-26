module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleCentered
public import Erdos931.Foundations.LaurentTraceLeading

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

@[expose] def integerMean (F : RatFunc ℂ) (u : ℂ) (h : ℂ → ℂ) : ℂ :=
  (∑ a∈(F.num-C u*F.denom).roots.toFinset,
    (rootMultiplicity a (F.num-C u*F.denom):ℂ)*h a)/(F.num.natDegree:ℂ)

/-- Exact forward square trace for a genuine integer ratio, including
both actual polar coefficients. -/
theorem integerBipolar_forwardSquare
    (F G : RatFunc ℂ) (m d : ℕ) (hm : 0<m) (hd : 0<d)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d) :
    ∃ P : ℂ[X], P.natDegree≤2*d ∧
      P.coeff (2*d)=((G.num.leadingCoeff/F.num.leadingCoeff^d)^2+
        (G.num.coeff 0/(F.num.coeff 0)^d)^2)/2 ∧
      ∀ u, P.eval u=integerMean F u (fun a=>(normalizedMapAt G a)^2) := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by
    rw [hGQ,hGM]; nlinarith
  have hFn : F.num≠0 := by intro h; rw [h,natDegree_zero] at hFM; omega
  have hFl := leadingCoeff_ne_zero.mpr hFn
  have hFc := ratFunc_num_constant_ne_zero F hFr (by omega : 0<F.denom.natDegree)
  have hMn : (F.num.natDegree:ℂ)≠0 := by exact_mod_cast (show F.num.natDegree≠0 by omega)
  obtain ⟨P,hP,hc,he⟩ := actualMapPowerTrace_coeff F G 2 (2*d) hFr hGr hF hG
    (Or.inr ⟨by omega,by rw [hGM,hGQ]; ring⟩) (by rw [hFM,hGM]; ring) (by omega)
  refine ⟨C (F.num.natDegree:ℂ)⁻¹*P,(natDegree_C_mul_le _ _).trans hP,?_,?_⟩
  · rw [coeff_C_mul,hc,hFM,hFQ,show 2*m-m=m by omega]
    have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    rw [div_pow,div_pow,← pow_mul,← pow_mul]
    simp only [inv_pow, Nat.mul_comm d 2]
    field_simp [hFl,hFc,hmC]
  · intro u
    rw [eval_mul,eval_C,he,integerMean,div_eq_mul_inv,mul_comm]
    rfl

/-- Reverse trace of each actual power below the twice-integral slope
has degree at most one; the highest power has exact quadratic coefficient. -/
theorem integerBipolar_reversePower
    (F G : RatFunc ℂ) (m d i : ℕ) (hm : 0<m) (hd : 0<d) (hi : i≤2*d)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d) :
    ∃ Q : ℂ[X], Q.natDegree≤2 ∧
      Q.coeff 2=(if i=2*d then
        ((F.num.leadingCoeff^(2*d)/G.num.leadingCoeff^2)+
          ((F.num.coeff 0)^(2*d)/(G.num.coeff 0)^2))/2 else 0) ∧
      ∀ u,Q.eval u=integerMean G u (fun a=>(normalizedMapAt F a)^i) := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by
    rw [hGQ,hGM]; nlinarith
  have hGn : G.num≠0 := by intro h; rw [h,natDegree_zero] at hGM; nlinarith
  have hGl := leadingCoeff_ne_zero.mpr hGn
  have hGc := ratFunc_num_constant_ne_zero G hGr (by rw [hGQ]; exact Nat.mul_pos hm hd)
  have hDn : (G.num.natDegree:ℂ)≠0 := by exact_mod_cast (show G.num.natDegree≠0 by nlinarith)
  have hmode : (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    ⟨by rw [hGM,hGQ]; ring,by omega⟩
  by_cases hit : i=2*d
  · subst i
    obtain ⟨Q,hQ,hc,he⟩ := actualMapPowerTrace_coeff G F (2*d) 2 hGr hFr hG hF
      (Or.inr hmode) (by rw [hGM,hFM]; ring) (by decide)
    refine ⟨C (G.num.natDegree:ℂ)⁻¹*Q,(natDegree_C_mul_le _ _).trans hQ,?_,?_⟩
    · rw [ite_eq_left rfl,coeff_C_mul,hc,hGM,hGQ,show 2*m*d-m*d=m*d by omega]
      have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp [hGl,hGc,hmC,hdC]
    · intro u
      rw [eval_mul,eval_C,he,integerMean,div_eq_mul_inv,mul_comm]
      rfl
  · have hNum : (F.num^i).natDegree ≤ i * F.num.natDegree := by
      exact natDegree_pow_le
    obtain ⟨Q,hQ,he⟩ := normalizedFractionTrace_degree G F (F.num^i) i hGr hG hF
      (Or.inr hmode) hNum
    have hlt : Q.natDegree<2 := by
      rw [hGM,hFM] at hQ
      by_contra! hh
      have h := Nat.mul_le_mul_left (2*m*d) hh
      have h' := h.trans hQ
      have hi' : i<2*d := lt_of_le_of_ne hi hit
      nlinarith
    refine ⟨C (G.num.natDegree:ℂ)⁻¹*Q,(natDegree_C_mul_le _ _).trans hlt.le,?_,?_⟩
    · rw [ite_eq_right hit,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hlt,mul_zero]
    · intro u
      rw [eval_mul,eval_C,he,integerMean,div_eq_mul_inv,mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      simp only [normalizedMapAt,eval_pow,div_pow]
      conv_rhs =>
        rw [ratFunc_denom_eq_X_pow F hFr,eval_pow,eval_X,← pow_mul]
      rw [Nat.mul_comm i]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_forwardSquare
#print axioms Conjectures.Erdos.P931.integerBipolar_reversePower
