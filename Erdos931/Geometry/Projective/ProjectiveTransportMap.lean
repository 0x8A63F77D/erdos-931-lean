module
public import Erdos931.Geometry.Projective.ProjectiveTransportOrder

@[expose] public section

/-! Actual RatFunc pullback and all-projective-point order equality,
proved by factorization of the reduced numerator and denominator. -/
namespace Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]

def chartPoly (a : K) : K[X] →ₐ[K] RatFunc K := aeval (chartParameter a)

omit [DecidableEq K] [IsAlgClosed K] in
theorem chartPoly_linear (a r : K) :
    chartPoly a (X-C r) = chartParameter a - RatFunc.C r := by
  simp [chartPoly]

omit [DecidableEq K] [IsAlgClosed K] in
private theorem factorProd_ne (φ : K[X] →+* RatFunc K)
    (h : ∀ r : K, φ (X-C r) ≠ 0) (S : Multiset K) :
    φ (S.map (fun r => X-C r)).prod ≠ 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    exact mul_ne_zero (h r) ih

omit [DecidableEq K] [IsAlgClosed K] in
private theorem chartFactorProd_ne (a : K) (S : Multiset K) :
    chartPoly a (S.map (fun r => X-C r)).prod ≠ 0 := by
  exact factorProd_ne (chartPoly a).toRingHom (fun r => by
    change chartPoly a (X-C r) ≠ 0
    rw [chartPoly_linear]
    exact chartLinear_ne a r) S

omit [DecidableEq K] in
private theorem factorPoly_eq (p : K[X]) :
    C p.leadingCoeff * (p.roots.map (fun r => X-C r)).prod = p :=
  C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree

omit [DecidableEq K] in
theorem chartPoly_ne_zero (a : K) {p : K[X]} (hp : p ≠ 0) :
    chartPoly a p ≠ 0 := by
  rw [← factorPoly_eq p, map_mul]
  have hc : chartPoly a (C p.leadingCoeff) = RatFunc.C p.leadingCoeff := by simp [chartPoly]
  rw [hc]
  exact mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr (leadingCoeff_ne_zero.mpr hp))
    (chartFactorProd_ne a p.roots)

omit [DecidableEq K] in
theorem chartPoly_injective (a : K) : Function.Injective (chartPoly a) := by
  intro p q h
  by_contra hn
  exact chartPoly_ne_zero a (sub_ne_zero.mpr hn) (by rw [map_sub, h, sub_self])

/-- The actual polynomial evaluation homomorphism at a+1/t extends to
the rational function field. -/
def chartMap (a : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (chartPoly a)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (chartPoly_injective a))

omit [DecidableEq K] in
theorem chartMap_apply (a : K) (f : RatFunc K) :
    chartMap a f = chartPoly a f.num / chartPoly a f.denom :=
  RatFunc.liftAlgHom_apply _ _ _

omit [IsAlgClosed K] in
private theorem factorProd_order (a : K) (P : Point K) (S : Multiset K) :
    pOrder P (chartPoly a (S.map (fun r => X-C r)).prod) =
      pOrder (chartPoint a P) (algebraMap K[X] (RatFunc K) (S.map (fun r => X-C r)).prod) := by
  induction S using Multiset.induction_on with
  | empty => simp [pOrder_one]
  | cons r S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    have hl : chartPoly a (X-C r) ≠ 0 := by rw [chartPoly_linear]; exact chartLinear_ne a r
    have hr : algebraMap K[X] (RatFunc K) (X-C r) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero r)
    rw [pOrder_mul P hl (chartFactorProd_ne a S),
      pOrder_mul (chartPoint a P) hr (factorProd_ne (algebraMap K[X] (RatFunc K))
        (fun u => RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero u)) S),
      chartPoly_linear, chartLinear_order, ih]
    simp

theorem chartPoly_order (a : K) (P : Point K) {p : K[X]} (hp : p ≠ 0) :
    pOrder P (chartPoly a p) = pOrder (chartPoint a P) (algebraMap K[X] (RatFunc K) p) := by
  have h := leadingCoeff_ne_zero.mpr hp
  rw [← factorPoly_eq p, map_mul, map_mul]
  have hc : chartPoly a (C p.leadingCoeff) = RatFunc.C p.leadingCoeff := by simp [chartPoly]
  have hz : RatFunc.C p.leadingCoeff ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr h
  rw [hc, RatFunc.algebraMap_C, pOrder_mul P hz (chartFactorProd_ne a p.roots),
    pOrder_mul (chartPoint a P) hz (factorProd_ne (algebraMap K[X] (RatFunc K))
      (fun u => RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero u)) p.roots),
    pOrder_const, pOrder_const, factorProd_order]

/-- Exact order transfer for every nonzero rational function at
every point of the projective parameter line. -/
theorem chartMap_order (a : K) (P : Point K) {f : RatFunc K} (hf : f ≠ 0) :
    pOrder P (chartMap a f) = pOrder (chartPoint a P) f := by
  rw [chartMap_apply, pOrder_div P (chartPoly_ne_zero a (RatFunc.num_ne_zero hf))
    (chartPoly_ne_zero a f.denom_ne_zero),
    chartPoly_order a P (RatFunc.num_ne_zero hf), chartPoly_order a P f.denom_ne_zero,
    ← pOrder_div (chartPoint a P) (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf))
      (RatFunc.algebraMap_ne_zero f.denom_ne_zero), RatFunc.num_div_denom]

/-- If infinity is already the chosen point, no reparameterization;
otherwise move the chosen finite point to infinity. -/
def parameterChange (base : Point K) : RatFunc K →ₐ[K] RatFunc K :=
  match base with
  | none => AlgHom.id K (RatFunc K)
  | some a => chartMap a

def pointChange (base : Point K) : Point K ≃ Point K :=
  match base with
  | none => Equiv.refl _
  | some a => chartEquiv a

omit [IsAlgClosed K] in
theorem pointChange_infinity (base : Point K) : pointChange base none = base := by
  cases base <;> rfl

theorem parameterChange_order (base P : Point K) {f : RatFunc K} (hf : f ≠ 0) :
    pOrder P (parameterChange base f) = pOrder (pointChange base P) f := by
  cases base with
  | none => rfl
  | some a => exact chartMap_order a P hf

omit [DecidableEq K] in
theorem parameterChange_const (base : Point K) (a : K) :
    parameterChange base (RatFunc.C a) = RatFunc.C a :=
  (parameterChange base).commutes a

omit [DecidableEq K] in
theorem parameterChange_nonConstant (base : Point K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) :
    ∀ c : K, parameterChange base f ≠ RatFunc.C c := by
  intro c he
  apply hf c
  apply (parameterChange base).injective
  change parameterChange base f = parameterChange base (RatFunc.C c)
  rw [parameterChange_const, he]

#print axioms chartMap_order
#print axioms parameterChange_order
#print axioms parameterChange_nonConstant
end
end Conjectures.Erdos.P931.ProjectiveTransport

