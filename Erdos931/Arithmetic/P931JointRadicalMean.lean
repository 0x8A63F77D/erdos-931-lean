module

public import Erdos931.Arithmetic.P931JointRadicalBridge
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Data.Finset.Preimage

/-!
The rational specialization of the existing joint-radical support estimate.
The upstream definitions, normalized places and finite sums are reused. The
final consumer is explicitly parameterized by the *actual* upstream
JointRadicalBound proposition; this module does not assert its heavy proof.
-/

public section
noncomputable section

namespace P931.UpstreamRadical

open NumberField
open Polynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-- At a finite place of the rational number field the ramification index
is one: the actual upstream place degree is e*f. -/
theorem rat_fin_e (v : FinPlace ℚ) : v.e = 1 := by
  have hd := Place.rat_deg (Place.fin v)
  change v.e * v.f = 1 at hd
  have hle : v.e ≤ 1 := hd ▸ Nat.le_mul_of_pos_right v.e v.f_pos
  exact Nat.le_antisymm hle v.e_pos

theorem rat_fin_step (v : FinPlace ℚ) :
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin v) =
      Real.log (v.resPrime.val : ℝ) := by
  simp only [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step,
    rat_fin_e, Nat.cast_one, div_one]

theorem jointRad_inf_zero {ι : Type} (z : ι → ℚ) (v : InfinitePlace ℚ) :
    jointRad z (Place.inf v) = 0 := by
  classical
  unfold jointRad
  split_ifs <;> rfl

theorem jointRad_fin_le_log {ι : Type} (z : ι → ℚ) (v : FinPlace ℚ) :
    jointRad z (Place.fin v) ≤ Real.log (v.resPrime.val : ℝ) := by
  classical
  unfold jointRad
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le)
  · rw [rat_fin_step]

/-- No factor is counted twice: distinct rational finite places have
distinct residue primes. This is the actual mean of jointRad, bounded by
the logarithmic sum over any finite set containing its prime support. -/
theorem jointRad_mean_le_primeSum {ι : Type} [Fintype ι] (z : ι → ℚ)
    (h0 : ∀ i, z i ≠ 0) (h1 : ∀ i, z i ≠ 1) (s : Finset ℕ)
    (h : ∀ v : FinPlace ℚ, v.resPrime.val ∉ s → jointRad z (Place.fin v) = 0) :
    Gauge.mean (jointRad z) ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
  classical
  let p : FinPlace ℚ → ℕ := fun v => v.resPrime.val
  have pinj : Function.Injective p :=
    Subtype.val_injective.comp FinPlace.rat_resPrime_injective
  let t := s.preimage p pinj.injOn
  have hs : Function.support (fun v : FinPlace ℚ => jointRad z (Place.fin v)) ⊆
      (t : Set (FinPlace ℚ)) := by
    intro v hv
    have hmem : p v ∈ s := by
      by_contra hn
      exact hv (h v hn)
    change v ∈ s.preimage p pinj.injOn
    exact Finset.mem_preimage.mpr hmem
  have hf : Function.HasFiniteSupport (jointRad z) :=
    (Gauge.light_place _).mp (light_jointRad h0 h1)
  rw [Gauge.mean_place]
  simp only [Place.rat_weight, one_mul]
  rw [Place.finsum_split hf,
    Finset.sum_eq_zero (fun v _ => jointRad_inf_zero z v), zero_add,
    finsum_eq_sum_of_support_subset _ hs]
  calc
    ∑ v ∈ t, jointRad z (Place.fin v) ≤ ∑ v ∈ t, Real.log (p v : ℝ) :=
      Finset.sum_le_sum (fun v _ => jointRad_fin_le_log z v)
    _ = ∑ q ∈ t.image p, Real.log (q : ℝ) := by
      rw [Finset.sum_image pinj.injOn]
    _ ≤ ∑ q ∈ s, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_preimage.mp hv
      · intro q _ _
        by_cases hq : q = 0
        · simp [hq]
        · exact Real.log_nonneg (by exact_mod_cast (show (1 : ℕ) ≤ q by omega))

/-- The actual consecutive-label Belyi family consumes the support lemma.
It is sufficient to cover the finite primes dividing the scales, the
consecutive products and the residual integral polynomial values. -/
theorem marked_jointRad_mean_le {ι : Type} [Fintype ι] (k : ι → ℕ)
    (m : ∀ i, MarkedModel (k i)) (x : ι → ℤ) (s : Finset ℕ)
    (h0 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 0)
    (h1 : ∀ i, (m i).R.eval (x i : ℚ) ≠ 1)
    (hgood : ∀ v : FinPlace ℚ, v.resPrime.val ∉ s →
      ∀ i, (¬ (v.resPrime.val : ℤ) ∣ (m i).badScale) ∧
        (¬ (v.resPrime.val : ℤ) ∣ (intU (k i)).eval (x i)) ∧
        (¬ (v.resPrime.val : ℤ) ∣ (m i).vModel.numerator.eval (x i))) :
    Gauge.mean (jointRad (fun i => (m i).R.eval (x i : ℚ))) ≤
      ∑ p ∈ s, Real.log (p : ℝ) := by
  apply jointRad_mean_le_primeSum _ h0 h1 s
  intro v hv
  exact jointRad_zero_of_good k m x v (hgood v hv)

/-- Interface reduction, explicitly conditional on the exact official
JointRadicalBound. Its future actual proof import discharges this
parameter; no substitute axiom is introduced. -/
theorem consume_jointRadicalBound (bound : JointRadicalBound) (ι : Type)
    [Fintype ι] (η : ℝ) (hη : 0 < η) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧ ∃ C : ℝ,
      ∀ z : ι → ℚ, MvPolynomial.aeval z P ≠ 0 →
        (∀ i, z i ≠ 0) → (∀ i, z i ≠ 1) →
        ∀ s : Finset ℕ,
          (∀ v : FinPlace ℚ, v.resPrime.val ∉ s → jointRad z (Place.fin v) = 0) →
          (1 - η) * (∑ i, height (z i)) ≤
            (∑ p ∈ s, Real.log (p : ℝ)) + C * cost 1 ℚ := by
  obtain ⟨P,hP,h⟩ := bound ι η hη
  obtain ⟨C,hC⟩ := h 1 zero_lt_one
  refine ⟨P,hP,C,?_⟩
  intro z hz h0 h1 s hs
  exact (hC ℚ z hz h0 h1).trans
    (add_le_add (jointRad_mean_le_primeSum z h0 h1 s hs)
      (le_rfl : C * cost 1 ℚ ≤ C * cost 1 ℚ))

end P931.UpstreamRadical

#print axioms P931.UpstreamRadical.rat_fin_e
#print axioms P931.UpstreamRadical.rat_fin_step
#print axioms P931.UpstreamRadical.jointRad_mean_le_primeSum
#print axioms P931.UpstreamRadical.marked_jointRad_mean_le
#print axioms P931.UpstreamRadical.consume_jointRadicalBound
