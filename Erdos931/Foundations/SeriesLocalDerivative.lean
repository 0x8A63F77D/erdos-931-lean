module
public import Erdos931.Foundations.SeriesJetOrders
public import Erdos931.Geometry.Projective.RationalMapRamification
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# The actual derivative in the translated local parameter

The Laurent derivative is already defined coefficientwise in mathlib.
Rather than expand a general Hahn convolution, we prove the shift
rule for a single monomial, use mathlib's PowerSeries derivation, then
extend Leibniz by the canonical monomial-times-power-series decomposition.
The resulting derivative commutes with the actual rational-function
local algebra homomorphism.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- A Laurent monomial shifts the coefficient index; this alone is
enough to extend the ordinary power-series Leibniz identity. -/
theorem laurent_derivative_single_mul (m : ℤ) (c : K) (f : LS K) :
    LaurentSeries.derivative K (HahnSeries.single m c * f) =
      HahnSeries.single (m - 1) ((m : K) * c) * f +
        HahnSeries.single m c * LaurentSeries.derivative K f := by
  ext j
  simp only [coeff_derivative_laurent, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_add', Pi.add_apply]
  rw [show j - (m - 1) = j + 1 - m by omega,
    show j - m + 1 = j + 1 - m by omega]
  push_cast
  ring

/-- Compatibility of the two existing formal derivatives. The only
special case is index -1, where differentiating the constant term
has coefficient zero. -/
theorem laurent_derivative_powerSeries (p : K⟦X⟧) :
    LaurentSeries.derivative K (p : LS K) = ((PowerSeries.derivative p : K⟦X⟧) : LS K) := by
  ext j
  rw [coeff_derivative_laurent, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hj : j < 0
  · rw [ite_eq_left hj]
    by_cases hj1 : j + 1 < 0
    · rw [ite_eq_left hj1, mul_zero]
    · have he : j + 1 = 0 := by omega
      rw [he, Int.cast_zero, zero_mul]
  · rw [ite_eq_right hj, ite_eq_right (show ¬ j + 1 < 0 by omega),
      PowerSeries.coeff_derivative]
    have hnat : (j + 1).natAbs = j.natAbs + 1 := by omega
    rw [hnat]
    have hjcast : (j : K) = (j.natAbs : K) := by
      have he : j = (j.natAbs : ℤ) := Int.eq_natAbs_of_nonneg (le_of_not_gt hj)
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : K)) he
    push_cast
    rw [hjcast]
    ring

private def laurentLeibniz (f g : LS K) : Prop :=
  LaurentSeries.derivative K (f * g) =
    LaurentSeries.derivative K f * g + f * LaurentSeries.derivative K g

private theorem laurentLeibniz_comm {f g : LS K} (h : laurentLeibniz f g) :
    laurentLeibniz g f := by
  unfold laurentLeibniz at h ⊢
  rw [mul_comm g f, h]
  ring

private theorem laurentLeibniz_single_left {f g : LS K} (h : laurentLeibniz f g)
    (m : ℤ) (c : K) : laurentLeibniz (HahnSeries.single m c * f) g := by
  unfold laurentLeibniz at h ⊢
  rw [mul_assoc, laurent_derivative_single_mul, h, laurent_derivative_single_mul]
  ring

private theorem laurentLeibniz_powerSeries (p q : K⟦X⟧) :
    laurentLeibniz (p : LS K) (q : LS K) := by
  unfold laurentLeibniz
  rw [← PowerSeries.coe_mul, laurent_derivative_powerSeries, PowerSeries.derivative.leibniz]
  simp only [smul_eq_mul, PowerSeries.coe_add, PowerSeries.coe_mul, laurent_derivative_powerSeries]
  ring

/-- Leibniz for genuine Laurent series, with no nonzero or regularity
hypothesis. This uses monomial shifts, not an additional axiom. -/
theorem laurent_derivative_mul (f g : LS K) :
    LaurentSeries.derivative K (f * g) =
      LaurentSeries.derivative K f * g + f * LaurentSeries.derivative K g := by
  have h0 := laurentLeibniz_powerSeries f.powerSeriesPart g.powerSeriesPart
  have h1 := laurentLeibniz_single_left h0 f.order (1 : K)
  have h2 := laurentLeibniz_single_left (laurentLeibniz_comm h1) g.order (1 : K)
  have h3 := laurentLeibniz_comm h2
  rw [LaurentSeries.single_order_mul_powerSeriesPart,
    LaurentSeries.single_order_mul_powerSeriesPart] at h3
  exact h3

theorem laurent_derivative_div (f g : LS K) (hg : g ≠ 0) :
    LaurentSeries.derivative K (f / g) =
      (LaurentSeries.derivative K f * g - f * LaurentSeries.derivative K g) / g ^ 2 := by
  have he := laurent_derivative_mul (f / g) g
  rw [div_mul_cancel₀ _ hg] at he
  apply (eq_div_iff (pow_ne_zero _ hg)).mpr
  calc
    _ = (LaurentSeries.derivative K f - f / g * LaurentSeries.derivative K g) * g := by
      rw [he]
      ring
    _ = _ := by
      rw [sub_mul, mul_assoc (f / g), mul_comm (LaurentSeries.derivative K g) g,
        ← mul_assoc, div_mul_cancel₀ _ hg]

/-- The polynomial-to-Laurent inclusion over the coefficient field.
Construct its algebra structure explicitly: the chosen polynomial and
Laurent algebra instances do not supply a scalar tower automatically. -/
def polyLaurentAlg : K[X] →ₐ[K] LS K where
  toRingHom := (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom
  commutes' c := by
    change (((C c : K[X]) : K⟦X⟧) : LS K) = algebraMap K (LS K) c
    rw [Polynomial.coe_C, PowerSeries.coe_C, LaurentSeries.algebraMap_apply]

/-- Polynomial expansion after the actual coordinate translation. -/
def localPolyAlg (a : K) : K[X] →ₐ[K] LS K :=
  polyLaurentAlg.comp (Polynomial.algEquivAevalXAddC a).toAlgHom

theorem localPolyAlg_apply (a : K) (p : K[X]) :
    localPolyAlg a p = polyAsLaurent (p.comp (X + C a)) := by
  change polyAsLaurent (Polynomial.algEquivAevalXAddC a p) = _
  rw [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval]

theorem localPolyAlg_injective (a : K) : Function.Injective (localPolyAlg a) := by
  intro p q he
  by_contra hn
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hn
  have h := polyAsLaurent_ne_zero
    ((Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr hpq)
  apply h
  rw [← localPolyAlg_apply, map_sub, he, sub_self]

/-- The unique fraction-field extension. This supplies the algebraic
compatibility of the previously defined ratLocalSeries, not just its
order. -/
def localRatAlg (a : K) : RatFunc K →ₐ[K] LS K :=
  RatFunc.liftAlgHom (localPolyAlg a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (localPolyAlg_injective a))

theorem localRatAlg_apply_fraction (a : K) (p q : K[X]) :
    localRatAlg a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      localPolyAlg a p / localPolyAlg a q :=
  RatFunc.liftAlgHom_apply_div _ _ _ _

theorem localRatAlg_apply (a : K) (f : RatFunc K) :
    localRatAlg a f = localPolyAlg a f.num / localPolyAlg a f.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact localRatAlg_apply_fraction a _ _

theorem localRatAlg_eq (a : K) (f : RatFunc K) :
    localRatAlg a f = ratLocalSeries a f := by
  rw [localRatAlg_apply, localPolyAlg_apply, localPolyAlg_apply]
  rfl

theorem localRatAlg_injective (a : K) : Function.Injective (localRatAlg a) :=
  RatFunc.liftAlgHom_injective (localPolyAlg a) (localPolyAlg_injective a)

theorem localPolyDerivative (a : K) (p : K[X]) :
    LaurentSeries.derivative K (localPolyAlg a p) = localPolyAlg a p.derivative := by
  rw [localPolyAlg_apply, polyAsLaurent, laurent_derivative_powerSeries,
    PowerSeries.derivative_coe, Polynomial.derivative_comp, Polynomial.derivative_X_add_C, one_mul]
  exact (localPolyAlg_apply a p.derivative).symm

/-- Actual global rational-function derivative, using the reduced
numerator, denominator and polynomial Wronskian from the ramification
module. -/
def rationalDerivative (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (wronskian f.num f.denom) /
    algebraMap K[X] (RatFunc K) (f.denom ^ 2)

/-- The real derivative semantics: expansion at a finite point
commutes with the rational derivative. The reduced-fraction
representation and local translated algebra map are both explicit. -/
theorem localRatDerivative_commutes (a : K) (f : RatFunc K) :
    localRatAlg a (rationalDerivative f) = LaurentSeries.derivative K (localRatAlg a f) := by
  have hq : localPolyAlg a f.denom ≠ 0 := fun h => f.denom_ne_zero
    (localPolyAlg_injective a (h.trans (map_zero _).symm))
  rw [rationalDerivative, localRatAlg_apply_fraction, wronskian, map_sub, map_mul, map_mul, map_pow,
    localRatAlg_apply a f, laurent_derivative_div _ _ hq, localPolyDerivative, localPolyDerivative]

theorem ratLocalSeries_derivative (a : K) (f : RatFunc K) :
    ratLocalSeries a (rationalDerivative f) = LaurentSeries.derivative K (ratLocalSeries a f) := by
  rw [← localRatAlg_eq, ← localRatAlg_eq]
  exact localRatDerivative_commutes a f

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.laurent_derivative_single_mul
#print axioms Conjectures.Erdos.P931.laurent_derivative_powerSeries
#print axioms Conjectures.Erdos.P931.laurent_derivative_mul
#print axioms Conjectures.Erdos.P931.laurent_derivative_div
#print axioms Conjectures.Erdos.P931.localRatAlg_eq
#print axioms Conjectures.Erdos.P931.localRatAlg_injective
#print axioms Conjectures.Erdos.P931.ratLocalSeries_derivative

