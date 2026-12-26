module
public import Erdos931.Arithmetic.P931ArithmeticHeight
public import Erdos931.Arithmetic.P931HeightBound
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real polynomial asymptotics, transported through the actual rational
and integer polynomials in the official-height consumer. -/

public section
noncomputable section
namespace P931.UpstreamRadical

open Polynomial Filter Asymptotics OAI.NumberTheory.Transcendence.Arith
open scoped Topology

theorem real_polynomial_log_growth (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ T A B : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x →
      (p.natDegree : ℝ) * Real.log x - A ≤ Real.log |p.eval x| ∧
      Real.log |p.eval x| ≤ (p.natDegree : ℝ) * Real.log x + B := by
  obtain ⟨a,ha,hA⟩ := p.isEquivalent_atTop_lead.isBigO.exists_pos
  obtain ⟨b,hb,hB⟩ := p.isEquivalent_atTop_lead.isBigO_symm.exists_pos
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (hA.bound.and hB.bound)
  have hc : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  let l : ℝ := |p.leadingCoeff| / b
  let u : ℝ := a * |p.leadingCoeff|
  have hl : 0 < l := div_pos hc hb
  have hu : 0 < u := mul_pos ha hc
  refine ⟨max 1 T, -Real.log l, Real.log u, le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left 1 T).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  obtain ⟨hlo,hhi⟩ := hT x ((le_max_right 1 T).trans hx)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hxpos] at hlo hhi
  have hLower : l * x ^ p.natDegree ≤ |p.eval x| := by
    dsimp [l]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hb).mpr
    simpa only [mul_comm] using hhi
  have hUpper : |p.eval x| ≤ u * x ^ p.natDegree := by
    dsimp [u]
    simpa only [mul_assoc] using hlo
  have hEval : 0 < |p.eval x| :=
    (mul_pos hl (pow_pos hxpos _)).trans_le hLower
  have hlogL := Real.log_le_log (mul_pos hl (pow_pos hxpos _)) hLower
  have hlogU := Real.log_le_log hEval hUpper
  rw [Real.log_mul hl.ne' (pow_ne_zero _ hxpos.ne'), Real.log_pow] at hlogL
  rw [Real.log_mul hu.ne' (pow_ne_zero _ hxpos.ne'), Real.log_pow] at hlogU
  exact ⟨by linarith, by linarith⟩

theorem mapped_polynomial_log_growth {K : Type} [CommRing K] (f : K →+* ℝ)
    (hf : Function.Injective f) (p : K[X]) (hp : p ≠ 0) :
    ∃ T A B : ℝ, 1 ≤ T ∧ ∀ x : K, T ≤ f x →
      (p.natDegree : ℝ) * Real.log (f x) - A ≤ Real.log |f (p.eval x)| ∧
      Real.log |f (p.eval x)| ≤ (p.natDegree : ℝ) * Real.log (f x) + B := by
  have hq : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  obtain ⟨T,A,B,hT,h⟩ := real_polynomial_log_growth (p.map f) hq
  refine ⟨T,A,B,hT,?_⟩
  intro x hx
  have h' := h (f x) hx
  rw [Polynomial.natDegree_map_eq_of_injective hf, Polynomial.eval_map_apply] at h'
  exact h'

theorem IntegralModel.numerator_ne_zero {f : ℚ[X]} (m : IntegralModel f)
    (hf : f ≠ 0) : m.numerator ≠ 0 := by
  intro h
  have hh := m.map_eq
  rw [h, Polynomial.map_zero] at hh
  exact (smul_ne_zero m.scale_ne hf) hh.symm

theorem intU_degree (k : ℕ) : (intU k).natDegree = k := by
  rw [← Polynomial.natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (intU k), intU_map, P931.UpstreamBelyi.U_degree]

theorem MarkedModel.residual_real_degree {k : ℕ} (m : MarkedModel k) :
    (m.vModel.numerator.natDegree : ℝ) = (m.R.natDegree : ℝ) + 1 - (k : ℝ) := by
  have h : m.R.natDegree + 1 = k + m.V.natDegree := by
    rw [← m.E_degree, m.factorization,
      Polynomial.natDegree_mul (P931.UpstreamBelyi.U_nonzero k) m.V_nonzero,
      P931.UpstreamBelyi.U_degree]
  have hh : (m.R.natDegree : ℝ) + 1 = (k : ℝ) + (m.V.natDegree : ℝ) := by
    exact_mod_cast h
  rw [m.vModel.degree_eq]
  linarith

theorem MarkedModel.log_growth {k : ℕ} (m : MarkedModel k) (hk : 3 ≤ k) :
    ∃ T A B C : ℝ, 1 ≤ T ∧ ∀ x : ℤ, T ≤ (x : ℝ) →
      m.R.eval (x : ℚ) ≠ 0 →
      (m.R.natDegree : ℝ) * Real.log (x : ℝ) - A ≤ height (m.R.eval (x : ℚ)) ∧
      Real.log ((consecutiveBlock k x).natAbs : ℝ) ≤
        (k : ℝ) * Real.log (x : ℝ) + B ∧
      Real.log ((m.vModel.numerator.eval x).natAbs : ℝ) ≤
        ((m.R.natDegree : ℝ) + 1 - (k : ℝ)) * Real.log (x : ℝ) + C := by
  obtain ⟨TR,AR,_,hTR,hR⟩ := mapped_polynomial_log_growth (algebraMap ℚ ℝ)
    (FaithfulSMul.algebraMap_injective ℚ ℝ) m.R (ne_zero_of_natDegree_gt m.R_pos)
  have hu : intU k ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [intU_degree]; omega)
  obtain ⟨TU,_,BU,_,hU⟩ := mapped_polynomial_log_growth (algebraMap ℤ ℝ)
    (FaithfulSMul.algebraMap_injective ℤ ℝ) (intU k) hu
  obtain ⟨TV,_,BV,_,hV⟩ := mapped_polynomial_log_growth (algebraMap ℤ ℝ)
    (FaithfulSMul.algebraMap_injective ℤ ℝ) m.vModel.numerator
    (m.vModel.numerator_ne_zero m.V_nonzero)
  refine ⟨max TR (max TU TV), AR, BU, BV, hTR.trans (le_max_left _ _), ?_⟩
  intro x hx h0
  have hxR : TR ≤ (x : ℝ) := (le_max_left TR (max TU TV)).trans hx
  have hxU : TU ≤ (x : ℝ) := ((le_max_left TU TV).trans (le_max_right TR _)).trans hx
  have hxV : TV ≤ (x : ℝ) := ((le_max_right TU TV).trans (le_max_right TR _)).trans hx
  have hr := (hR (x : ℚ) (by simpa using hxR)).1
  have hR' : (m.R.natDegree : ℝ) * Real.log (x : ℝ) - AR ≤
      Real.log |(Rat.castHom ℝ) (m.R.eval (x : ℚ))| := by simpa using hr
  have hu' := (hU x (by simpa using hxU)).2
  have hv' := (hV x (by simpa using hxV)).2
  refine ⟨hR'.trans (rat_height_lower _ h0), ?_, ?_⟩
  · simpa [consecutiveBlock, intU_degree, Nat.cast_natAbs] using hu'
  · simpa [MarkedModel.residual_real_degree, Nat.cast_natAbs] using hv'

end P931.UpstreamRadical
#print axioms P931.UpstreamRadical.real_polynomial_log_growth
#print axioms P931.UpstreamRadical.mapped_polynomial_log_growth
#print axioms P931.UpstreamRadical.MarkedModel.residual_real_degree
#print axioms P931.UpstreamRadical.MarkedModel.log_growth
