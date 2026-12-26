module

public import Erdos931.Curves.P931BelyiBridge
public import Erdos931.Arithmetic.P931HeightPlaceBridge
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical

/-! The actual upstream joint radical has no contribution at a finite place
outside the union of fixed denominator primes and the roots of the two
integral factors. No new height inequality is assumed. -/

public section
noncomputable section

namespace P931.UpstreamRadical

open Polynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open P931.UpstreamBelyi

def intU (k : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range k, (X - C (-(i : ℤ)))

theorem intU_map (k : ℕ) : (intU k).map (algebraMap ℤ ℚ) = U k := by
  rw [intU, U_eq, Polynomial.map_prod]
  simp [label]

theorem eval_U_eq_intU (k : ℕ) (x : ℤ) :
    (U k).eval (x : ℚ) = (((intU k).eval x : ℤ) : ℚ) := by
  have h := congrArg (Polynomial.eval (algebraMap ℤ ℚ x)) (intU_map k)
  rw [eval_map_apply] at h
  simpa using h.symm

/-- A Belyi pair and the fixed integral models needed at finite places. -/
structure MarkedModel (k : ℕ) where
  R : ℚ[X]
  E : ℚ[X]
  V : ℚ[X]
  W : ℚ[X]
  R_pos : 0 < R.natDegree
  E_degree : E.natDegree = R.natDegree + 1
  identity : R * (R - 1) = derivative R * E
  factorization : E = U k * V
  V_nonzero : V ≠ 0
  V_degree : V.natDegree = R.natDegree + 1 - k
  power_eq : E ^ (R * (R - 1)).natDegree = R * (R - 1) * W
  rModel : IntegralModel R
  sModel : IntegralModel (R - 1)
  vModel : IntegralModel V
  wModel : IntegralModel W

theorem markedModel_exists (k : ℕ) : Nonempty (MarkedModel k) := by
  obtain ⟨R, E, V, hR, hE, hid, hpow, hfac, hv, hdeg⟩ :=
    exists_belyi_consecutive k
  obtain ⟨W, hw⟩ := hpow
  obtain ⟨rm⟩ := integralModel_exists R
  obtain ⟨sm⟩ := integralModel_exists (R - 1)
  obtain ⟨vm⟩ := integralModel_exists V
  obtain ⟨wm⟩ := integralModel_exists W
  exact ⟨⟨R,E,V,W,hR,hE,hid,hfac,hv,hdeg,hw,rm,sm,vm,wm⟩⟩

def MarkedModel.badScale {k : ℕ} (m : MarkedModel k) : ℤ :=
  m.rModel.scale * m.sModel.scale * m.vModel.scale * m.wModel.scale

theorem MarkedModel.badScale_ne {k : ℕ} (m : MarkedModel k) :
    m.badScale ≠ 0 := by
  unfold MarkedModel.badScale
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero m.rModel.scale_ne m.sModel.scale_ne)
    m.vModel.scale_ne) m.wModel.scale_ne

theorem MarkedModel.residual_degree {k : ℕ} (m : MarkedModel k) :
    m.vModel.numerator.natDegree = m.R.natDegree + 1 - k := by
  rw [m.vModel.degree_eq, m.V_degree]

private theorem not_dvd_scales {k : ℕ} (m : MarkedModel k) (p : ℤ)
    (h : ¬ p ∣ m.badScale) :
    (¬ p ∣ m.rModel.scale) ∧ (¬ p ∣ m.sModel.scale) ∧
      (¬ p ∣ m.vModel.scale) ∧ (¬ p ∣ m.wModel.scale) := by
  unfold MarkedModel.badScale at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h'
    exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _) _)
  · intro h'
    exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _) _)
  · intro h'
    exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _)
  · intro h'
    exact h (dvd_mul_of_dvd_right h' _)

/-- At a finite place outside the fixed denominator primes, a nonunit of
either R(x) or 1-R(x) must come from the consecutive block or the residual
integral factor. -/
theorem MarkedModel.eval_units {k : ℕ} (m : MarkedModel k) (v : FinPlace ℚ)
    (x : ℤ)
    (hb : ¬ (v.resPrime.val : ℤ) ∣ m.badScale)
    (hu : ¬ (v.resPrime.val : ℤ) ∣ (intU k).eval x)
    (hv : ¬ (v.resPrime.val : ℤ) ∣ m.vModel.numerator.eval x) :
    v.abv (m.R.eval (x : ℚ)) = 1 ∧
      v.abv (1 - m.R.eval (x : ℚ)) = 1 := by
  obtain ⟨hr,hs,hvscale,hw⟩ := not_dvd_scales m _ hb
  have hR := m.rModel.abv_eval_le_one v x hr
  have hS := m.sModel.abv_eval_le_one v x hs
  have hW := m.wModel.abv_eval_le_one v x hw
  have hV := (m.vModel.abv_eval_eq_one_iff v x hvscale).mpr hv
  have hU : v.abv ((U k).eval (x : ℚ)) = 1 := by
    rw [eval_U_eq_intU]
    exact (int_abv_eq_one_iff v _).mpr hu
  have hE : v.abv (m.E.eval (x : ℚ)) = 1 := by
    rw [m.factorization, eval_mul, map_mul, hU, hV, mul_one]
  have heq := congrArg (Polynomial.eval (x : ℚ)) m.power_eq
  simp only [eval_pow, eval_mul] at heq
  have hp := congrArg v.abv heq
  simp only [map_pow, map_mul, hE, one_pow] at hp
  have hab : v.abv (m.R.eval (x : ℚ)) *
      v.abv ((m.R - 1).eval (x : ℚ)) *
      v.abv (m.W.eval (x : ℚ)) ≤
      v.abv (m.R.eval (x : ℚ)) * v.abv ((m.R - 1).eval (x : ℚ)) :=
    mul_le_of_le_one_right (mul_nonneg (v.abv.nonneg _) (v.abv.nonneg _)) hW
  have hA : v.abv (m.R.eval (x : ℚ)) = 1 :=
    le_antisymm hR (hp.trans_le (hab.trans
      (mul_le_of_le_one_right (v.abv.nonneg _) hS)))
  have hB : v.abv ((m.R - 1).eval (x : ℚ)) = 1 :=
    le_antisymm hS (hp.trans_le (hab.trans
      (mul_le_of_le_one_left (v.abv.nonneg _) hR)))
  rw [eval_sub, eval_one] at hB
  refine ⟨hA, ?_⟩
  calc
    v.abv (1 - m.R.eval (x : ℚ)) = v.abv (-(m.R.eval (x : ℚ) - 1)) := by
      rw [neg_sub]
    _ = v.abv (m.R.eval (x : ℚ) - 1) :=
      v.abv.map_neg (m.R.eval (x : ℚ) - 1)
    _ = 1 := hB

/-- At all the good places in the prime-set comparison the actual OAI joint
radical vanishes. This uses the exact upstream term, not a surrogate. -/
theorem jointRad_zero_of_good
    {ι : Type} [Fintype ι] (k : ι → ℕ)
    (m : ∀ i, MarkedModel (k i)) (x : ι → ℤ) (v : FinPlace ℚ)
    (h : ∀ i, (¬ (v.resPrime.val : ℤ) ∣ (m i).badScale) ∧
      (¬ (v.resPrime.val : ℤ) ∣ (intU (k i)).eval (x i)) ∧
      (¬ (v.resPrime.val : ℤ) ∣ (m i).vModel.numerator.eval (x i))) :
    jointRad (fun i => (m i).R.eval (x i : ℚ)) (.fin v) = 0 := by
  classical
  unfold jointRad
  exact ite_eq_left (fun i => (m i).eval_units v (x i) (h i).1 (h i).2.1 (h i).2.2)

end P931.UpstreamRadical

#check OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound
#print axioms P931.UpstreamRadical.intU_map
#print axioms P931.UpstreamRadical.markedModel_exists
#print axioms P931.UpstreamRadical.MarkedModel.residual_degree
#print axioms P931.UpstreamRadical.MarkedModel.eval_units
#print axioms P931.UpstreamRadical.jointRad_zero_of_good
