module
public import Conjectures.Erdos.P931.IntegerBipolarAlternation

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- Between matched roots on separated levels there is no additional
root. All factors keep their sign, which gives an exact positive
ratio of polynomial differences without any differentiation. -/
theorem integerBipolar_interval_ratio
    {n : ℕ} (P : ℝ[X]) (a : ℝ) (A B : Fin n→ℝ)
    (hdeg : 0<P.natDegree) (hs : (P-C a).Splits)
    (hAe : Finset.univ.val.map A=(P-C a).roots)
    (hA : Monotone A) (hsep : ∀ i j,i<j→A i<B j ∧ B i<A j)
    (hlead : P.leadingCoeff≠0)
    (i : Fin n) (z : ℝ) (hz1 : min (A i) (B i)<z) (hz2 : z<max (A i) (B i)) :
    0<(P.eval z-a)/(P.eval (B i)-a) := by
  classical
  have hpos (j : Fin n) : 0<(z-A j)/(B i-A j) := by
    rcases lt_trichotomy j i with h|h|h
    · have h1 := hA h.le
      have h2 := (hsep j i h).1
      have hm : A j≤min (A i) (B i) := le_min h1 h2.le
      exact div_pos (sub_pos.mpr (hm.trans_lt hz1)) (sub_pos.mpr h2)
    · subst j
      rcases le_total (A i) (B i) with h|h
      · simp only [min_eq_left h,max_eq_right h] at hz1 hz2
        exact div_pos (sub_pos.mpr hz1) (sub_pos.mpr (hz1.trans hz2))
      · simp only [min_eq_right h,max_eq_left h] at hz1 hz2
        exact div_pos_of_neg_of_neg (sub_neg.mpr hz2) (sub_neg.mpr (hz1.trans hz2))
    · have h1 := hA h.le
      have h2 := (hsep i j h).2
      have hm : max (A i) (B i)≤A j := max_le h1 h2.le
      exact div_pos_of_neg_of_neg (sub_neg.mpr (hz2.trans_le hm)) (sub_neg.mpr h2)
  have hprod : 0<∏ j,(z-A j)/(B i-A j) := Finset.prod_pos fun j _=>hpos j
  rw [Finset.prod_div_distrib] at hprod
  rw [root_enum_eval_product P a A hAe hs hdeg z,
      root_enum_eval_product P a A hAe hs hdeg (B i),mul_div_mul_left _ _ hlead]
  exact hprod

/-- Every point strictly between matched roots of two different
levels has value strictly between those two levels. -/
theorem integerBipolar_interval_levels
    {n : ℕ} (P : ℝ[X]) (a b : ℝ) (hab : a<b)
    (A B : Fin n→ℝ) (hdeg : 0<P.natDegree)
    (ha : (P-C a).Splits) (hb : (P-C b).Splits)
    (hAe : Finset.univ.val.map A=(P-C a).roots)
    (hBe : Finset.univ.val.map B=(P-C b).roots)
    (hA : Monotone A) (hB : Monotone B)
    (hAv : ∀ i,P.eval (A i)=a) (hBv : ∀ i,P.eval (B i)=b)
    (hsep : ∀ i j,i<j→A i<B j ∧ B i<A j)
    (i : Fin n) (z : ℝ) (hz1 : min (A i) (B i)<z) (hz2 : z<max (A i) (B i)) :
    a<P.eval z ∧ P.eval z<b := by
  have hlead : P.leadingCoeff≠0 := by
    apply leadingCoeff_ne_zero.mpr
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  have ha' := integerBipolar_interval_ratio P a A B hdeg ha hAe hA hsep hlead i z hz1 hz2
  rw [hBv i] at ha'
  have hb' := integerBipolar_interval_ratio P b B A hdeg hb hBe hB
    (fun i j hij=>⟨(hsep i j hij).2,(hsep i j hij).1⟩) hlead i z
    (by simpa only [min_comm] using hz1) (by simpa only [max_comm] using hz2)
  rw [hAv i] at hb'
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp ha'),
    sub_neg.mp (((div_pos_iff.mp hb').resolve_left (fun h=> (not_lt_of_ge (sub_neg.mpr hab).le) h.2)).1)⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_interval_ratio
#print axioms Conjectures.Erdos.P931.integerBipolar_interval_levels
