module
public import Conjectures.Erdos.P931.ParameterLine

@[expose] public section

/-!
# Actual projective orders and the pole-adapted reciprocal chart

The finite projective point `some a` and point at infinity `none`
are the two genuine rational-function order charts. The reciprocal
coordinate t -> a + 1/t is represented as a RatFunc. All comparisons
below are actual rational-function orders, not designated integers.
-/
namespace Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev Point (K : Type*) := Option K

def pOrder (P : Point K) (f : RatFunc K) : ℤ :=
  match P with
  | none => infinityOrder f
  | some a => finiteOrder f a

theorem pOrder_mul (P : Point K) {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) :
    pOrder P (f*g) = pOrder P f + pOrder P g := by
  cases P with
  | none => exact infinityOrder_mul hf hg
  | some a => exact finiteOrder_mul a hf hg

theorem pOrder_div (P : Point K) {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) :
    pOrder P (f/g) = pOrder P f - pOrder P g := by
  have h := pOrder_mul P (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ _ hg] at h
  omega

theorem pOrder_const (P : Point K) (c : K) : pOrder P (RatFunc.C c) = 0 := by
  cases P <;> simp [pOrder, finiteOrder, infinityOrder]

theorem pOrder_one (P : Point K) : pOrder P (1 : RatFunc K) = 0 := by
  simpa only [map_one] using pOrder_const P (1 : K)

theorem linear_ne (r : K) : RatFunc.X - RatFunc.C r ≠ (0 : RatFunc K) := by
  have h : RatFunc.X - RatFunc.C r = algebraMap K[X] (RatFunc K) (X-C r) := by simp
  rw [h]
  exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero r)

variable [DecidableEq K]

theorem pOrder_linear (P : Point K) (r : K) :
    pOrder P (RatFunc.X - RatFunc.C r) =
      match P with
      | none => -1
      | some t => if t = r then 1 else 0 := by
  have h : RatFunc.X - RatFunc.C r = algebraMap K[X] (RatFunc K) (X-C r) := by simp
  rw [h]
  cases P with
  | none =>
    change -(RatFunc.intDegree (algebraMap K[X] (RatFunc K) (X-C r))) = -1
    rw [RatFunc.intDegree_polynomial, natDegree_X_sub_C]
    rfl
  | some t =>
    change ((rootMultiplicity t (RatFunc.num (algebraMap K[X] (RatFunc K) (X-C r))) : ℤ) -
      rootMultiplicity t (RatFunc.denom (algebraMap K[X] (RatFunc K) (X-C r)))) = _
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, rootMultiplicity_X_sub_C]
    have hm : rootMultiplicity t (1 : K[X]) = 0 := by rw [← count_roots]; simp
    simp [eq_comm, hm]

theorem pOrder_X (P : Point K) :
    pOrder P (RatFunc.X : RatFunc K) =
      match P with
      | none => -1
      | some t => if t = 0 then 1 else 0 := by
  simpa only [map_zero, sub_zero] using pOrder_linear P (0 : K)

/-- New parameter value t maps to a+t^-1, including the two
exchanged projective points. -/
def chartPoint (a : K) : Point K → Point K
  | none => some a
  | some t => if t = 0 then none else some (a + t⁻¹)

def unchartPoint (a : K) : Point K → Point K
  | none => some 0
  | some b => if b = a then none else some (b-a)⁻¹

theorem unchart_chart (a : K) (P : Point K) : unchartPoint a (chartPoint a P) = P := by
  cases P with
  | none => simp [chartPoint, unchartPoint]
  | some t =>
    by_cases ht : t = 0
    · simp [chartPoint, unchartPoint, ht]
    · have h : a + t⁻¹ ≠ a := by
        intro e
        exact inv_ne_zero ht (by linear_combination e)
      simp [chartPoint, unchartPoint, ht, h]

theorem chart_unchart (a : K) (P : Point K) : chartPoint a (unchartPoint a P) = P := by
  cases P with
  | none => simp [chartPoint, unchartPoint]
  | some b =>
    by_cases hb : b = a
    · simp [chartPoint, unchartPoint, hb]
    · simp [chartPoint, unchartPoint, hb, inv_ne_zero (sub_ne_zero.mpr hb)]

def chartEquiv (a : K) : Point K ≃ Point K where
  toFun := chartPoint a
  invFun := unchartPoint a
  left_inv := unchart_chart a
  right_inv := chart_unchart a

def chartParameter (a : K) : RatFunc K := RatFunc.C a + RatFunc.X⁻¹

omit [DecidableEq K] in
theorem chartLinear_same (a : K) :
    chartParameter a - RatFunc.C a = (1 : RatFunc K) / RatFunc.X := by
  unfold chartParameter
  rw [add_sub_cancel_left, one_div]

omit [DecidableEq K] in
theorem chartLinear_diff {a r : K} (h : a ≠ r) :
    chartParameter a - RatFunc.C r =
      (RatFunc.C (a-r) * (RatFunc.X - RatFunc.C (r-a)⁻¹)) / RatFunc.X := by
  have hc : RatFunc.C (a-r) * RatFunc.C (r-a)⁻¹ = -(1 : RatFunc K) := by
    rw [← map_mul, show (a-r) * (r-a)⁻¹ = -(1 : K) by
      rw [← neg_sub r a, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm h))], map_neg, map_one]
  apply (eq_div_iff RatFunc.X_ne_zero).2
  unfold chartParameter
  calc
    _ = (RatFunc.C a - RatFunc.C r) * RatFunc.X + 1 := by
      rw [show RatFunc.C a + RatFunc.X⁻¹ - RatFunc.C r =
        (RatFunc.C a - RatFunc.C r) + RatFunc.X⁻¹ by ring, add_mul,
        inv_mul_cancel₀ RatFunc.X_ne_zero]
    _ = _ := by rw [← map_sub, mul_sub, hc, sub_neg_eq_add]

omit [DecidableEq K] in
theorem chartLinear_ne (a r : K) : chartParameter a - RatFunc.C r ≠ 0 := by
  by_cases h : a = r
  · subst r
    rw [chartLinear_same]
    exact div_ne_zero one_ne_zero RatFunc.X_ne_zero
  · rw [chartLinear_diff h]
    exact div_ne_zero (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr h)) (linear_ne _))
      RatFunc.X_ne_zero

/-- Verify the local multiplicity transformation for every linear
factor, including the moved finite pole and the old infinity. -/
theorem chartLinear_order (a r : K) (P : Point K) :
    pOrder P (chartParameter a - RatFunc.C r) =
      pOrder (chartPoint a P) (RatFunc.X - RatFunc.C r) := by
  rw [pOrder_linear]
  by_cases h : a = r
  · subst r
    rw [chartLinear_same, pOrder_div P one_ne_zero RatFunc.X_ne_zero, pOrder_one, pOrder_X]
    cases P with
    | none => simp [chartPoint]
    | some t =>
      by_cases ht : t = 0
      · simp [chartPoint, ht]
      · have h : a + t⁻¹ ≠ a := by
          intro e
          exact inv_ne_zero ht (by linear_combination e)
        simp [chartPoint, ht, h]
  · rw [chartLinear_diff h, pOrder_div P
        (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr h)) (linear_ne _))
        RatFunc.X_ne_zero, pOrder_mul P
        ((_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr h)) (linear_ne _),
        pOrder_const, pOrder_linear, pOrder_X]
    cases P with
    | none => simp [chartPoint, h]
    | some t =>
      by_cases ht : t = 0
      · have hu : (r-a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm h))
        simp [chartPoint, ht, Ne.symm hu]
      · have e : t = (r-a)⁻¹ ↔ a + t⁻¹ = r := by
          constructor
          · intro e
            rw [e, inv_inv]
            ring
          · intro e
            have e' : t⁻¹ = r-a := by linear_combination e
            rw [← e', inv_inv]
        simp [chartPoint, ht, e]

#print axioms chartLinear_order
#print axioms chartEquiv
#print axioms pOrder_div
end
end Conjectures.Erdos.P931.ProjectiveTransport

