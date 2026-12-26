module
public import Erdos931.Curves.P931CurveBase
public import Erdos931.Arithmetic.P931ArithmeticSupport
public import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Preimage

/-! Actual formal radical estimate at integral shifted coordinate values:
the projective radical of [1,u,v,1] is bounded by the logarithms of the
two (nonzero) integers. No assumption about the abstract curve is used. -/

public section
noncomputable section
namespace P931.UpstreamCurve
open P931.UpstreamRadical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open NumberField
open scoped Classical

theorem rational_radical_le_primeSum {ι : Type} [Fintype ι] (z : ι → ℚ)
    (h0 : ∀ i, z i ≠ 0) (s : Finset ℕ)
    (h : ∀ v : FinPlace ℚ, v.resPrime.val ∉ s → localRad z (Place.fin v) = 0) :
    radical z ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
  classical
  let p : FinPlace ℚ → ℕ := fun v => v.resPrime.val
  have pinj : Function.Injective p :=
    Subtype.val_injective.comp FinPlace.rat_resPrime_injective
  let t := s.preimage p pinj.injOn
  have hs : Function.support (fun v : FinPlace ℚ => localRad z (Place.fin v)) ⊆
      (t : Set (FinPlace ℚ)) := by
    intro v hv
    have hm : p v ∈ s := by
      by_contra hn
      exact hv (h v hn)
    change v ∈ s.preimage p pinj.injOn
    exact Finset.mem_preimage.mpr hm
  rw [radical_eq_mean, Gauge.mean_place]
  simp only [Place.rat_weight,one_mul]
  rw [Place.finsum_split (localRad_fin h0),
    Finset.sum_eq_zero (fun v _ => localRad_inf z v),zero_add,
    finsum_eq_sum_of_support_subset _ hs]
  calc
    ∑ v ∈ t, localRad z (Place.fin v) ≤ ∑ v ∈ t, Real.log (p v : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← rat_fin_step v]
      exact localRad_le z (Place.fin v)
    _ = ∑ q ∈ t.image p, Real.log (q : ℝ) := by rw [Finset.sum_image pinj.injOn]
    _ ≤ ∑ q ∈ s, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_preimage.mp hv
      · intro q _ _
        by_cases hq : q=0
        · simp [hq]
        · exact Real.log_nonneg (by exact_mod_cast (show (1:ℕ) ≤ q by omega))

@[expose] def intTuple (u v : ℤ) : Fin 4 → ℤ := ![1,u,v,1]

theorem integer_tuple_radical_bound (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    radical (fun i => (intTuple u v i : ℚ)) ≤
      Real.log (u.natAbs : ℝ) + Real.log (v.natAbs : ℝ) := by
  let z : Fin 4 → ℚ := fun i => (intTuple u v i : ℚ)
  let n := (u*v).natAbs
  have hprod : u*v ≠ 0 := mul_ne_zero hu hv
  have hn : n ≠ 0 := by simpa [n] using hprod
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    fin_cases i <;> simp [z,intTuple,hu,hv]
  have hs : ∀ w : FinPlace ℚ, w.resPrime.val ∉ n.primeFactors →
      localRad z (Place.fin w) = 0 := by
    intro w hw
    have hnot : ¬ (w.resPrime.val : ℤ) ∣ u*v := by
      intro hd
      exact hw (Nat.mem_primeFactors.mpr ⟨w.resPrime.property,
        Int.natCast_dvd.mp hd,hn⟩)
    have hnu : ¬ (w.resPrime.val:ℤ) ∣ u := fun h => hnot (dvd_mul_of_dvd_left h v)
    have hnv : ¬ (w.resPrime.val:ℤ) ∣ v := fun h => hnot (dvd_mul_of_dvd_right h u)
    have hU := (int_abv_eq_one_iff w u).mpr hnu
    have hV := (int_abv_eq_one_iff w v).mpr hnv
    have hAll : ∀ i, w.abv (z i) = 1 := by
      intro i
      fin_cases i <;> simp [z,intTuple,hU,hV]
    exact localRad_eq_zero (fun i j => (hAll i).trans (hAll j).symm)
  have h := (rational_radical_le_primeSum z hz n.primeFactors hs).trans
    (primeSum_le_log n hn)
  have hu' : (u.natAbs : ℝ) ≠ 0 := by
    exact_mod_cast (show u.natAbs ≠ 0 by simpa using hu)
  have hv' : (v.natAbs : ℝ) ≠ 0 := by
    exact_mod_cast (show v.natAbs ≠ 0 by simpa using hv)
  change radical z ≤ _
  calc
    radical z ≤ Real.log (n : ℝ) := h
    _ = _ := by dsimp [n]; rw [Int.natAbs_mul,Nat.cast_mul,Real.log_mul hu' hv']

open OAI.NumberTheory.Vojta.Unbounded.Four

theorem integerK_eq_cast (u : ℤ) : integerK u = (u : K) := by
  simp [integerK]

theorem height_integerK_abs (u : ℤ) (hu : u ≠ 0) :
    height (integerK u) = Real.log (u.natAbs : ℝ) := by
  rw [integerK_eq_cast,height_intCast]
  have hnorm : ‖u‖ = (u.natAbs : ℝ) := by simp [Int.norm_eq_abs]
  have hnat : 1 ≤ (u.natAbs : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (show u.natAbs ≠ 0 by simpa using hu))
  rw [hnorm,max_eq_right hnat]

theorem actual_integral_tuple_radical (E : Num) [NumberField E]
    (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    rad E (fun i => integerK (intTuple u v i)) ≤
      height (integerK u) + height (integerK v) := by
  let z : Fin 4 → ℚ := fun i => (intTuple u v i : ℚ)
  have hmem : ∀ i, integerK (intTuple u v i) ∈ E := fun i => by
    rw [integerK_eq_cast]
    exact IntermediateField.intCast_mem E _
  rw [rad_eq hmem, height_integerK_abs _ hu, height_integerK_abs _ hv]
  have hmap : (fun i => (⟨integerK (intTuple u v i),hmem i⟩ : E)) =
      (fun i => algebraMap ℚ E (z i)) := by
    funext i
    apply Subtype.ext
    simp [z,integerK]
  rw [hmap]
  have hz : ∀ i, z i ≠ 0 := by
    intro i
    fin_cases i <;> simp [z,intTuple,hu,hv]
  exact (radical_map_le (algebraMap ℚ E) hz).trans (integer_tuple_radical_bound u v hu hv)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.rational_radical_le_primeSum
#print axioms P931.UpstreamCurve.integer_tuple_radical_bound
#print axioms P931.UpstreamCurve.actual_integral_tuple_radical
