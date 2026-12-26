module
public import Erdos931.Foundations.P931ShiftedResidues
public import Erdos931.Arithmetic.P931CurveHeightComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Specialization of the actual official curve Sufficiency theorem to
generic translated integral coordinates. The positive log genus gives
strictly compatible degree ratios; the resulting height inequalities
bound the sum of both translated coordinate heights. -/

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open NumberField
open scoped Classical

theorem shifted_integral_heights_bounded (s : Curve)
    (hx : Nonconstant (s.χ 0)) (hy : Nonconstant (s.χ 1))
    (hlog : 0 < 2 * (genus s.Fn : ℝ) - 2 + ((poleUnion (s.χ 0) (s.χ 1)).card : ℝ)) :
    ∃ a b : ℤ, ∃ H : ℝ, ∀ (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (u v : ℤ),
      P.Reg (s.χ 0) → P.Reg (s.χ 1) →
      P.res (s.χ 0) = integerK u → P.res (s.χ 1) = integerK v →
      u ≠ a → v ≠ b →
      height (integerK (u-a)) + height (integerK (v-b)) ≤ H := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨a,b,hmarks⟩ := shiftedTuple_generic_marks_count (s.χ 0) (s.χ 1) hx hy
  let t := shiftedTuple (s.χ 0) (s.χ 1) (integerK a) (integerK b)
  let N : ℝ := (fdeg (s.χ 0) : ℝ) + (fdeg (s.χ 1) : ℝ)
  let L : ℝ := 2*(genus s.Fn : ℝ)-2+(marks t).ncard
  let m : ℝ := deg (lineDiv t)
  have hn : 0 < N := by
    dsimp [N]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hx.fdeg_pos) (by positivity)
  have hNL : N < L := by
    dsimp [N,L,t]
    rw [hmarks]
    push_cast
    linarith
  have hL : 0 < L := hn.trans hNL
  have hm : 0 < m := by
    obtain ⟨P,hP⟩ := hx.exists_pole
    have hp : 0 < poles (s.χ 0) P := by simpa only [poles_apply_pos] using hP
    have hsup : (0 : Divisor s.Fn) ≤ poles (s.χ 0) ⊔ poles (s.χ 1) :=
      (poles_nonneg (s.χ 0)).trans le_sup_left
    have hle : poles (s.χ 0) ≤ poles (s.χ 0) ⊔ poles (s.χ 1) := le_sup_left
    have hd : 0 < deg (poles (s.χ 0) ⊔ poles (s.χ 1)) :=
      hp.trans_le ((hle P).trans (coeff_le_deg hsup P))
    dsimp [m,t]
    rw [shiftedTuple_lineDiv]
    exact_mod_cast hd
  obtain ⟨c,hcL,hcN⟩ := exists_between (div_lt_div_of_pos_left hm hn hNL)
  have hc : 0 < c := (div_pos hm hL).trans hcL
  have hM : m < c*L := (div_lt_iff₀ hL).mp hcL
  have hcN' : c*N < m := (lt_div_iff₀ hn).mp hcN
  have hgap : N/m < 1/c := (div_lt_div_iff₀ hm hc).mpr (by nlinarith only [hcN'])
  obtain ⟨r,hrN,hrc⟩ := exists_between hgap
  have hr : 0 < r := (div_pos hn hm).trans hrN
  have hNr : N < r*m := (div_lt_iff₀ hm).mp hrN
  have hpos : 0 < 1-r*c := by
    have hh := (lt_div_iff₀ hc).mp hrc
    linarith
  have ht : ∀ i, t i ≠ 0 := shiftedTuple_ne_zero hx hy _ _
  have hgen : IntermediateField.adjoin K (Set.range t) = ⊤ :=
    shiftedTuple_generate s _ _
  obtain ⟨C,hC⟩ := actualSufficiency s.Fn t ht hgen c hc (.inr hM) 1 zero_lt_one
  have hdeg : (deg (poles (s.χ 0-algebraMap K s.Fn (integerK a))) : ℝ) +
      (deg (poles (s.χ 1-algebraMap K s.Fn (integerK b))) : ℝ) <
      r * (deg (lineDiv t) : ℝ) := by
    rw [poles_sub_C,poles_sub_C,deg_poles,deg_poles]
    change N < r*m
    exact hNr
  obtain ⟨A,hA⟩ := two_pole_height_comparison t ht
    (s.χ 0-algebraMap K s.Fn (integerK a)) (s.χ 1-algebraMap K s.Fn (integerK b))
    r hr.le hdeg
  let E : Num := ⊥
  let : NumberField E := {}
  refine ⟨a,b,(r*C*cost 1 E+A)/(1-r*c),?_⟩
  intro P u v hpu hpv hu hv hna hnb
  have hres := actual_shifted_residues P (s.χ 0) (s.χ 1) a b u v hpu hpv hu hv
  change P.res ∘ t = _ at hres
  have hmem : ∀ i, P.res (t i) ∈ E := by
    intro i
    change (P.res ∘ t) i ∈ E
    rw [hres]
    change integerK (intTuple (u-a) (v-b) i) ∈ E
    rw [integerK_eq_cast]
    exact IntermediateField.intCast_mem E _
  have hresU : P.res (s.χ 0-algebraMap K s.Fn (integerK a)) = integerK (u-a) := by
    exact congrFun hres (1:Fin 4)
  have hresV : P.res (s.χ 1-algebraMap K s.Fn (integerK b)) = integerK (v-b) := by
    simpa [t,shiftedTuple,intTuple,Function.comp_def] using congrFun hres (2:Fin 4)
  have hrad : rad E (P.res ∘ t) ≤ height (integerK (u-a)) + height (integerK (v-b)) := by
    rw [hres]
    exact actual_integral_tuple_radical E _ _ (sub_ne_zero.mpr hna) (sub_ne_zero.mpr hnb)
  have hest := (hC P E hmem).trans
    (add_le_add (mul_le_mul_of_nonneg_left hrad hc.le) le_rfl)
  have hsum := hA P
  rw [hresU,hresV] at hsum
  apply (le_div_iff₀ hpos).mpr
  have hmul := mul_le_mul_of_nonneg_left hest hr.le
  nlinarith only [hmul,hsum]

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.shifted_integral_heights_bounded
