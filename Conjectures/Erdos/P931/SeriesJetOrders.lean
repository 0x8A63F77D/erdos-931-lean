module
public import Conjectures.Erdos.P931.ParameterLine
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

/-!
# Actual Laurent-series local logarithmic jets

We use coefficient vanishing, rather than assigning a finite order to
the zero function. The Euler cancellation therefore also covers a
vanishing intermediate jet. The series of a reduced rational fraction
in the translated local coordinate has exactly the earlier finite
order. All local statements are on genuine formal Laurent series.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries PowerSeries
noncomputable section

variable {K : Type*} [Field K]
abbrev LS (K : Type*) [Field K] := LaurentSeries K

/-- Order at least n, including zero. -/
def jetOrder (n : ℤ) (f : LS K) : Prop :=
  ∀ j : ℤ, j < n → f.coeff j = 0

theorem jetOrder_of_order {f : LS K} {n : ℤ} (h : n ≤ f.order) :
    jetOrder n f := fun _ hj => HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le h)

theorem order_of_jetOrder {f : LS K} {n : ℤ} (h : jetOrder n f) (hf : f ≠ 0) :
    n ≤ f.order := by
  by_contra! hh
  exact hf (HahnSeries.coeff_order_eq_zero.mp (h _ hh))

theorem exactOrder_of_coeff {f : LS K} {n : ℤ} (h : jetOrder n f)
    (hc : f.coeff n ≠ 0) : f.order = n :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (order_of_jetOrder h (HahnSeries.ne_zero_of_coeff_ne_zero hc))

theorem jetOrder_succ {f : LS K} {n : ℤ} (h : jetOrder n f) (hc : f.coeff n = 0) :
    jetOrder (n + 1) f := by
  intro j hj
  by_cases he : j = n
  · rw [he]
    exact hc
  · exact h j (by omega)

theorem jetOrder_zero (n : ℤ) : jetOrder n (0 : LS K) := by
  intro j _
  simp

theorem jetOrder_sub {f g : LS K} {n : ℤ} (hf : jetOrder n f) (hg : jetOrder n g) :
    jetOrder n (f - g) := by
  intro j hj
  simp [HahnSeries.coeff_sub, hf j hj, hg j hj]

theorem jetOrder_smul {f : LS K} {n : ℤ} (hf : jetOrder n f) (a : K) :
    jetOrder n (a • f) := by
  intro j hj
  simp [HahnSeries.coeff_smul, hf j hj]

theorem jetOrder_mul {f g : LS K} {m n : ℤ} (hf : jetOrder m f) (hg : jetOrder n g) :
    jetOrder (m + n) (f * g) := by
  by_cases h1 : f = 0
  · rw [h1, zero_mul]
    exact jetOrder_zero _
  by_cases h2 : g = 0
  · rw [h2, mul_zero]
    exact jetOrder_zero _
  apply jetOrder_of_order
  rw [HahnSeries.order_mul h1 h2]
  exact add_le_add (order_of_jetOrder hf h1) (order_of_jetOrder hg h2)

/-- Product coefficient at a certified lower order, also when
either of the two leading coefficients vanishes. -/
theorem coeff_mul_at_bound {f g : LS K} {m n : ℤ} (hf : jetOrder m f) (hg : jetOrder n g) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  by_cases hfc : f.coeff m = 0
  · rw [hfc, zero_mul]
    exact jetOrder_mul (jetOrder_succ hf hfc) hg _ (by omega)
  by_cases hgc : g.coeff n = 0
  · rw [hgc, mul_zero]
    exact jetOrder_mul hf (jetOrder_succ hg hgc) _ (by omega)
  have h1 := exactOrder_of_coeff hf hfc
  have h2 := exactOrder_of_coeff hg hgc
  have he := HahnSeries.coeff_mul_order_add_order f g
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h1, h2] at he
  exact he

theorem order_div_exact {f g : LS K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  have h := HahnSeries.order_mul (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ _ hg] at h
  omega

theorem coeff_div_at_bound {f g : LS K} {m n : ℤ}
    (hf : jetOrder m f) (hg : jetOrder n g)
    (hfc : f.coeff m ≠ 0) (hgc : g.coeff n ≠ 0) :
    jetOrder (m - n) (f / g) ∧
      (f / g).coeff (m - n) = f.coeff m / g.coeff n := by
  have hf0 := HahnSeries.ne_zero_of_coeff_ne_zero hfc
  have hg0 := HahnSeries.ne_zero_of_coeff_ne_zero hgc
  have ho : (f / g).order = m - n := by
    rw [order_div_exact hf0 hg0, exactOrder_of_coeff hf hfc, exactOrder_of_coeff hg hgc]
  have hq := jetOrder_of_order ho.ge
  refine ⟨hq, ?_⟩
  have he := coeff_mul_at_bound hq hg
  rw [div_mul_cancel₀ _ hg0, sub_add_cancel] at he
  exact (eq_div_iff hgc).mpr he.symm

/-- The Laurent series of a polynomial in the local parameter. -/
def polyAsLaurent (p : K[X]) : LS K := ((p : K⟦X⟧) : LS K)

theorem polyAsLaurent_coeff (p : K[X]) (n : ℕ) :
    (polyAsLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [polyAsLaurent, LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]

theorem polyAsLaurent_order {p : K[X]} (hp : p ≠ 0) :
    (polyAsLaurent p).order = (p.natTrailingDegree : ℤ) := by
  apply exactOrder_of_coeff
  · intro j hj
    rw [polyAsLaurent, PowerSeries.coeff_coe]
    by_cases hz : j < 0
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
      omega
  · rw [polyAsLaurent_coeff]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp

theorem polyAsLaurent_ne_zero {p : K[X]} (hp : p ≠ 0) : polyAsLaurent p ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (p.natTrailingDegree : ℤ))
  rw [polyAsLaurent_coeff]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp

/-- Expansion of the actual reduced RatFunc fraction after t = a + τ. -/
def ratLocalSeries (a : K) (f : RatFunc K) : LS K :=
  polyAsLaurent (f.num.comp (Polynomial.X + Polynomial.C a)) /
    polyAsLaurent (f.denom.comp (Polynomial.X + Polynomial.C a))

/-- The Laurent expansion order is not a new independent hypothesis:
it is exactly the finiteOrder defined on the actual RatFunc fraction. -/
theorem ratLocalSeries_order (a : K) (f : RatFunc K) (hf : f ≠ 0) :
    (ratLocalSeries a f).order = finiteOrder f a := by
  have hn := (Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr (RatFunc.num_ne_zero hf)
  have hd := (Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr f.denom_ne_zero
  unfold ratLocalSeries
  rw [order_div_exact (polyAsLaurent_ne_zero hn) (polyAsLaurent_ne_zero hd),
    polyAsLaurent_order hn, polyAsLaurent_order hd,
    ← Polynomial.rootMultiplicity_eq_natTrailingDegree,
    ← Polynomial.rootMultiplicity_eq_natTrailingDegree]
  rfl

/-- Actual coefficient formula for Laurent differentiation. -/
theorem coeff_derivative_laurent (f : LS K) (j : ℤ) :
    (LaurentSeries.derivative K f).coeff j = ((j + 1 : ℤ) : K) * f.coeff (j + 1) := by
  simp [LaurentSeries.derivative_apply, zsmul_eq_mul]

theorem jetOrder_derivative {f : LS K} {n : ℤ} (hf : jetOrder n f) :
    jetOrder (n - 1) (LaurentSeries.derivative K f) := by
  intro j hj
  rw [coeff_derivative_laurent, hf _ (by omega), mul_zero]

/-- A normalized Euler operator uses an actual series v=τ+O(τ²). -/
def eulerStep (v : LS K) (n : ℤ) (f : LS K) : LS K :=
  v * LaurentSeries.derivative K f - (n : K) • f

/-- The main cancellation: (v d/dτ − n) raises the order by one.
No nonzero assumption on f or its derivative is necessary. -/
theorem eulerStep_raises {v f : LS K} {n : ℤ} (hv : jetOrder 1 v) (hc : v.coeff 1 = 1)
    (hf : jetOrder n f) : jetOrder (n + 1) (eulerStep v n f) := by
  have hp := jetOrder_mul hv (jetOrder_derivative hf)
  rw [show (1 : ℤ) + (n - 1) = n by omega] at hp
  have hbase : jetOrder n (eulerStep v n f) := jetOrder_sub hp (jetOrder_smul hf _)
  apply jetOrder_succ hbase
  have he := coeff_mul_at_bound hv (jetOrder_derivative hf)
  rw [show (1 : ℤ) + (n - 1) = n by omega, hc, one_mul,
    coeff_derivative_laurent, show n - 1 + 1 = n by omega] at he
  simp only [eulerStep, HahnSeries.coeff_sub, he, HahnSeries.coeff_smul, smul_eq_mul, sub_self]

/-- A nonzero constant is an exact order-zero Laurent series. -/
def seriesConstant (a : K) : LS K := HahnSeries.single 0 a

theorem seriesConstant_coeff (a : K) : (seriesConstant a).coeff 0 = a := by
  simp [seriesConstant]

theorem seriesConstant_order (a : K) : jetOrder 0 (seriesConstant a) := by
  intro j hj
  simp [seriesConstant, ne_of_lt hj]

/-- If f has a nonzero residue a at a simple pole, then a/f is the
normalized local Euler coefficient τ+O(τ²). -/
theorem normalizedEulerCoeff {f : LS K} (a : K) (ha : a ≠ 0)
    (hf : jetOrder (-1) f) (hc : f.coeff (-1) = a) :
    jetOrder 1 (seriesConstant a / f) ∧ (seriesConstant a / f).coeff 1 = 1 := by
  have hcc : (seriesConstant a).coeff 0 ≠ 0 := by rw [seriesConstant_coeff]; exact ha
  have hfc : f.coeff (-1) ≠ 0 := by rw [hc]; exact ha
  have h := coeff_div_at_bound (seriesConstant_order a) hf hcc hfc
  norm_num [seriesConstant_coeff, hc, ha] at h
  exact h

/-- A genuine positive-order root has a logarithmic derivative with
simple pole and residue its exact root order. -/
theorem logarithmicDerivative_root [CharZero K] {f : LS K} {n : ℤ}
    (hn : 0 < n) (hf : jetOrder n f) (hc : f.coeff n ≠ 0) :
    jetOrder (-1) (LaurentSeries.derivative K f / f) ∧
      (LaurentSeries.derivative K f / f).coeff (-1) = (n : K) := by
  have hdc : (LaurentSeries.derivative K f).coeff (n - 1) = (n : K) * f.coeff n := by
    rw [coeff_derivative_laurent, show n - 1 + 1 = n by omega]
  have hdn : (LaurentSeries.derivative K f).coeff (n - 1) ≠ 0 := by
    rw [hdc]
    exact mul_ne_zero (by exact_mod_cast (ne_of_gt hn)) hc
  have h := coeff_div_at_bound (jetOrder_derivative hf) hf hdn hc
  rw [show n - 1 - n = -1 by omega, hdc, mul_div_cancel_right₀ _ hc] at h
  exact h

/-- The exact shared-point A,B,C jet orders from the manuscript. The
inputs are genuine Laurent expansions of the two logarithmic
differential coefficients at their common simple pole. The result
does not assume three independent vanishing quantities. -/
theorem sharedJetOrders (f g : LS K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : jetOrder (-1) f) (hg : jetOrder (-1) g)
    (hfa : f.coeff (-1) = a) (hgb : g.coeff (-1) = b) :
    let v := seriesConstant a / f
    let r := b / a
    let A := (g / f) / seriesConstant r - 1
    let B := eulerStep v 1 A
    let C := eulerStep v 2 B
    jetOrder 1 A ∧ jetOrder 2 B ∧ jetOrder 3 C := by
  dsimp only
  have hv := normalizedEulerCoeff a ha hf hfa
  have hfc : f.coeff (-1) ≠ 0 := by rw [hfa]; exact ha
  have hgc : g.coeff (-1) ≠ 0 := by rw [hgb]; exact hb
  have hr := coeff_div_at_bound hg hf hgc hfc
  norm_num [hfa, hgb] at hr
  have hrn : (g / f).coeff 0 ≠ 0 := by rw [hr.2]; exact div_ne_zero hb ha
  have hcn : (seriesConstant (b / a)).coeff 0 ≠ 0 := by
    rw [seriesConstant_coeff]
    exact div_ne_zero hb ha
  have hscaled := coeff_div_at_bound hr.1 (seriesConstant_order (b / a)) hrn hcn
  norm_num [seriesConstant_coeff, hr.2, div_ne_zero hb ha] at hscaled
  have hone : jetOrder 0 (1 : LS K) := by
    intro j hj
    simp [HahnSeries.coeff_one, ne_of_lt hj]
  have hA : jetOrder 1 ((g / f) / seriesConstant (b / a) - 1) := by
    have hbase := jetOrder_sub hscaled.1 hone
    have he : ((g / f) / seriesConstant (b / a) - 1).coeff 0 = 0 := by
      simp [HahnSeries.coeff_sub, hscaled.2, HahnSeries.coeff_one]
    exact jetOrder_succ hbase he
  have hB := eulerStep_raises hv.1 hv.2 hA
  have hC := eulerStep_raises hv.1 hv.2 hB
  exact ⟨hA, hB, hC⟩

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.coeff_mul_at_bound
#print axioms Conjectures.Erdos.P931.coeff_div_at_bound
#print axioms Conjectures.Erdos.P931.ratLocalSeries_order
#print axioms Conjectures.Erdos.P931.eulerStep_raises
#print axioms Conjectures.Erdos.P931.logarithmicDerivative_root
#print axioms Conjectures.Erdos.P931.sharedJetOrders

