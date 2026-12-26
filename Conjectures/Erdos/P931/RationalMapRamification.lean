module
public import Conjectures.Erdos.P931.ParameterLine
public import Conjectures.Erdos.P931.DegreeWindow

@[expose] public section

/-!
# Rational-map ramification on the parameter line

A common pole has been moved to infinity. No Riemann--Hurwitz theorem
is assumed: the finite ramification budget follows from the degree
of the polynomial Wronskian of the reduced numerator and denominator.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Coefficient numerator of the derivative of a fraction. -/
def wronskian (p q : K[X]) : K[X] := p.derivative * q - p * q.derivative

theorem wronskian_shift (p q : K[X]) (c : K) :
    wronskian (p - C c * q) q = wronskian p q := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

theorem wronskian_swap (p q : K[X]) : wronskian q p = -wronskian p q := by
  unfold wronskian
  ring

/-- The Wronskian budget is one less than the sum of the two degrees. -/
theorem wronskian_degree_bound [CharZero K] (p q : K[X]) (h : q.natDegree < p.natDegree) :
    (wronskian p q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases hq : q.natDegree = 0
  · rw [wronskian, derivative_of_natDegree_zero hq, mul_zero, sub_zero]
    have hm := natDegree_mul_le (p := p.derivative) (q := q)
    rw [natDegree_derivative, hq] at hm
    omega
  · have h1 := natDegree_mul_le (p := p.derivative) (q := q)
    have h2 := natDegree_mul_le (p := p) (q := q.derivative)
    rw [natDegree_derivative] at h1 h2
    unfold wronskian
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

/-- Degrees of numerator and denominator differ. Their leading derivative
terms cannot cancel in characteristic zero. -/
theorem wronskian_ne_zero [CharZero K] (p q : K[X]) (hq : q ≠ 0)
    (h : q.natDegree < p.natDegree) : wronskian p q ≠ 0 := by
  intro hz
  have hp : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at h
    omega
  have he : p.derivative * q = p * q.derivative := sub_eq_zero.mp hz
  have hc := congrArg leadingCoeff he
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative, leadingCoeff_derivative] at hc
  have hn : (p.leadingCoeff * q.leadingCoeff) *
      ((p.natDegree : K) - (q.natDegree : K)) = 0 := by
    linear_combination hc
  have hl : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have hdeg := sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hl)
  have hd : p.natDegree = q.natDegree := by exact_mod_cast hdeg
  omega

/-- Exact local ramification multiplicity at a finite zero of a fraction
whose denominator is nonzero there. The proof factors the numerator at
that point; the remaining leading coefficient is n times two nonzero
values. This avoids any appeal to global geometry. -/
theorem wronskian_root_loss [CharZero K] {p q : K[X]} (hp : p ≠ 0) (a : K)
    (hm : 0 < rootMultiplicity a p) (hq : q.eval a ≠ 0) :
    rootMultiplicity a (wronskian p q) = rootMultiplicity a p - 1 := by
  obtain ⟨r, hr, hrnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hre : r.eval a ≠ 0 := by
    intro he
    exact hrnd (dvd_iff_isRoot.mpr he)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, rootMultiplicity a p = n + 1 :=
    ⟨rootMultiplicity a p - 1, by omega⟩
  let L : K[X] := X - C a
  let R : K[X] := C ((n : K) + 1) * r * q + L * (r.derivative * q - r * q.derivative)
  have hR : R.eval a ≠ 0 := by
    simp only [R, L, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hre) hq
  have hR0 : R ≠ 0 := by
    intro he
    exact hR (by rw [he, eval_zero])
  have hRmult : rootMultiplicity a R = 0 :=
    rootMultiplicity_eq_zero (show ¬ R.IsRoot a from hR)
  have hL : L ≠ 0 := X_sub_C_ne_zero a
  have hwr : wronskian p q = L ^ n * R := by
    rw [wronskian, hr, hn, derivative_mul, derivative_pow_succ, derivative_X_sub_C, mul_one]
    change (C ((n : K) + 1) * L ^ n * r + L ^ (n + 1) * r.derivative) * q -
      L ^ (n + 1) * r * q.derivative = L ^ n * R
    rw [pow_succ]
    unfold R
    ring
  rw [hwr, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hL) hR0),
    hRmult, add_zero, hn]
  have hpow : rootMultiplicity a (L ^ n) = n := by
    classical
    rw [← count_roots, roots_pow]
    change (n • (X - C a : K[X]).roots).count a = n
    rw [roots_X_sub_C]
    simp
  rw [hpow]
  omega

/-- A reduced fraction with a pole at infinity. -/
structure InfinityPoleMap (K : Type*) [Field K] where
  map : RatFunc K
  degree_lt : map.denom.natDegree < map.num.natDegree

namespace InfinityPoleMap
variable (F : InfinityPoleMap K)

def M : ℕ := F.map.num.natDegree
def Q : ℕ := F.map.denom.natDegree
def W : K[X] := wronskian F.map.num F.map.denom
def fiberPoly (c : K) : K[X] := F.map.num - C c * F.map.denom

theorem M_pos : 0 < F.M := by
  unfold M
  have h := F.degree_lt
  omega

theorem W_ne_zero [CharZero K] : F.W ≠ 0 :=
  wronskian_ne_zero _ _ F.map.denom_ne_zero F.degree_lt

theorem W_degree [CharZero K] : F.W.natDegree ≤ F.M + F.Q - 1 :=
  wronskian_degree_bound _ _ F.degree_lt

theorem fiberPoly_degree (c : K) : (F.fiberPoly c).natDegree = F.M := by
  apply natDegree_sub_eq_left_of_natDegree_lt
  exact (natDegree_C_mul_le c F.map.denom).trans_lt F.degree_lt

theorem fiberPoly_ne_zero (c : K) : F.fiberPoly c ≠ 0 := by
  intro hz
  have h := F.fiberPoly_degree c
  rw [hz, natDegree_zero] at h
  have hm := F.M_pos
  omega

/-- No finite point can annihilate both reduced numerator and denominator. -/
theorem not_both_eval_zero (a : K) (hn : F.map.num.eval a = 0)
    (hd : F.map.denom.eval a = 0) : False := by
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom F.map
  have h := congrArg (fun p : K[X] => p.eval a) huv
  simp [eval_add, eval_mul, hn, hd] at h

theorem fiber_eval_denom_ne_zero (c a : K) (h : (F.fiberPoly c).eval a = 0) :
    F.map.denom.eval a ≠ 0 := by
  intro hd
  have hn : F.map.num.eval a = 0 := by
    simpa [fiberPoly, eval_sub, eval_mul, hd] using h
  exact F.not_both_eval_zero a hn hd

theorem fiber_local_ramification [CharZero K] (c a : K) (h : 0 < rootMultiplicity a (F.fiberPoly c)) :
    rootMultiplicity a F.W + 1 = rootMultiplicity a (F.fiberPoly c) := by
  have he : (F.fiberPoly c).eval a = 0 := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mp h
  have hw := wronskian_root_loss (F.fiberPoly_ne_zero c) a h
    (F.fiber_eval_denom_ne_zero c a he)
  change rootMultiplicity a (wronskian (F.map.num - C c * F.map.denom) F.map.denom) =
    rootMultiplicity a (F.fiberPoly c) - 1 at hw
  rw [wronskian_shift] at hw
  change rootMultiplicity a F.W = rootMultiplicity a (F.fiberPoly c) - 1 at hw
  omega

theorem pole_local_ramification [CharZero K] (a : K) (h : 0 < rootMultiplicity a F.map.denom) :
    rootMultiplicity a F.W + 1 = rootMultiplicity a F.map.denom := by
  classical
  have hd : F.map.denom.eval a = 0 :=
    (rootMultiplicity_pos F.map.denom_ne_zero).mp h
  have hn : F.map.num.eval a ≠ 0 := fun hn => F.not_both_eval_zero a hn hd
  have hw := wronskian_root_loss F.map.denom_ne_zero a h hn
  rw [wronskian_swap, ← count_roots, roots_neg, count_roots] at hw
  change rootMultiplicity a F.W = rootMultiplicity a F.map.denom - 1 at hw
  omega

variable [DecidableEq K]

def fiberSet (c : K) : Finset K := (F.fiberPoly c).roots.toFinset
def poles : Finset K := F.map.denom.roots.toFinset
def marks (S : Finset K) : Finset K := S.biUnion F.fiberSet
def b : ℕ := F.poles.card + 1

theorem fiberSet_disjoint {c d : K} (hcd : c ≠ d) :
    Disjoint (F.fiberSet c) (F.fiberSet d) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have h1 : (F.fiberPoly c).eval a = 0 :=
    (mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha)
  have h2 : (F.fiberPoly d).eval a = 0 :=
    (mem_roots (F.fiberPoly_ne_zero d)).mp (Multiset.mem_toFinset.mp hb)
  have hq := F.fiber_eval_denom_ne_zero c a h1
  simp only [fiberPoly, eval_sub, eval_mul, eval_C, sub_eq_zero] at h1 h2
  have he : (c - d) * F.map.denom.eval a = 0 := by
    linear_combination h2 - h1
  exact hcd (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hq))

theorem pairwise_fibers (S : Finset K) :
    (S : Set K).PairwiseDisjoint F.fiberSet := by
  intro c _ d _ h
  exact F.fiberSet_disjoint h

theorem marks_disjoint_poles (S : Finset K) : Disjoint (F.marks S) F.poles := by
  apply Finset.disjoint_left.mpr
  intro a ham hap
  obtain ⟨c, _, hac⟩ := Finset.mem_biUnion.mp ham
  have he : (F.fiberPoly c).eval a = 0 :=
    (mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp hac)
  have hd : F.map.denom.eval a = 0 :=
    (mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hap)
  exact F.fiber_eval_denom_ne_zero c a he hd

variable [IsAlgClosed K]

theorem fiber_count (c : K) :
    ∑ a ∈ F.fiberSet c, rootMultiplicity a (F.fiberPoly c) = F.M := by
  exact (rootMultiplicity_sum (F.fiberPoly c) _
    (fun _ ha => Multiset.mem_toFinset.mpr ha)).trans (F.fiberPoly_degree c)

theorem fiber_ramification [CharZero K] (c : K) :
    (∑ a ∈ F.fiberSet c, rootMultiplicity a F.W) + (F.fiberSet c).card = F.M := by
  calc
    _ = ∑ a ∈ F.fiberSet c, (rootMultiplicity a F.W + 1) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ a ∈ F.fiberSet c, rootMultiplicity a (F.fiberPoly c) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact F.fiber_local_ramification c a ((rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
        ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha)))
    _ = F.M := F.fiber_count c

theorem poles_ramification [CharZero K] :
    (∑ a ∈ F.poles, rootMultiplicity a F.W) + F.poles.card = F.Q := by
  calc
    _ = ∑ a ∈ F.poles, (rootMultiplicity a F.W + 1) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ a ∈ F.poles, rootMultiplicity a F.map.denom := by
      apply Finset.sum_congr rfl
      intro a ha
      exact F.pole_local_ramification a ((rootMultiplicity_pos F.map.denom_ne_zero).mpr
        ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp ha)))
    _ = F.Q := rootMultiplicity_sum F.map.denom _ (fun _ ha => Multiset.mem_toFinset.mpr ha)

theorem marks_ramification [CharZero K] (S : Finset K) :
    (∑ a ∈ F.marks S, rootMultiplicity a F.W) + (F.marks S).card = S.card * F.M := by
  rw [marks, Finset.sum_biUnion (F.pairwise_fibers S), Finset.card_biUnion (F.pairwise_fibers S),
    ← Finset.sum_add_distrib]
  simp [F.fiber_ramification]

/-- The exact all-fiber capacity and finite ramification inequality of
the actual rational map. The contribution of the finite poles is
subtracted from the Wronskian degree, leaving M+b-2. -/
theorem actual_budget [CharZero K] (S : Finset K) :
    ((F.marks S).card : ℤ) ≤ (S.card : ℤ) * F.M ∧
    (S.card : ℤ) * F.M - (F.marks S).card ≤ (F.M : ℤ) + F.b - 2 := by
  have hm := F.marks_ramification S
  have hp := F.poles_ramification
  let U := F.marks S ∪ F.poles
  let V := U ∪ F.W.roots.toFinset
  have hs : ∑ a ∈ V, rootMultiplicity a F.W = F.W.natDegree :=
    rootMultiplicity_sum F.W V (fun a ha => Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ha))
  have hb : (∑ a ∈ U, rootMultiplicity a F.W) ≤ F.W.natDegree := by
    rw [← hs]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro a _ _
    exact Nat.zero_le _
  have hu : (∑ a ∈ U, rootMultiplicity a F.W) =
      (∑ a ∈ F.marks S, rootMultiplicity a F.W) +
        ∑ a ∈ F.poles, rootMultiplicity a F.W :=
    Finset.sum_union (F.marks_disjoint_poles S)
  rw [hu] at hb
  have hw := F.W_degree
  have hpos := F.M_pos
  have hm' : ((∑ a ∈ F.marks S, rootMultiplicity a F.W) : ℤ) +
      ((F.marks S).card : ℤ) = (S.card : ℤ) * F.M := by exact_mod_cast hm
  have hp' : ((∑ a ∈ F.poles, rootMultiplicity a F.W) : ℤ) +
      (F.poles.card : ℤ) = (F.Q : ℤ) := by exact_mod_cast hp
  have hb' : ((∑ a ∈ F.marks S, rootMultiplicity a F.W) : ℤ) +
      ((∑ a ∈ F.poles, rootMultiplicity a F.W) : ℤ) ≤ (F.W.natDegree : ℤ) := by exact_mod_cast hb
  unfold b
  constructor
  · omega
  · omega

end InfinityPoleMap

variable [DecidableEq K] [IsAlgClosed K]

/-- Actual map pair with common poles at infinity and in the affine
parameter line, and the explicit exclusive-mark bound supplied by
the arithmetic normalization. No ramification inequalities need to
be assumed; they are derived in `actual_budget`. -/
def markBudgetOfMaps [CharZero K] (F G : InfinityPoleMap K) (S T : Finset K)
    (hP : F.poles = G.poles)
    (hE : (((F.marks S) \ (G.marks T)).card : ℤ) +
      (((G.marks T) \ (F.marks S)).card : ℤ) ≤ 2 - (F.b : ℤ)) :
    MarkBudget where
  k := S.card
  l := T.card
  M := F.M
  D := G.M
  b := F.b
  shared := ((F.marks S) ∩ (G.marks T)).card
  earlyOnly := ((F.marks S) \ (G.marks T)).card
  lateOnly := ((G.marks T) \ (F.marks S)).card
  earlyOnly_nonneg := Int.natCast_nonneg _
  lateOnly_nonneg := Int.natCast_nonneg _
  early_capacity := by
    have he := Finset.card_inter_add_card_sdiff (F.marks S) (G.marks T)
    have h := (F.actual_budget S).1
    omega
  late_capacity := by
    have he := Finset.card_inter_add_card_sdiff (G.marks T) (F.marks S)
    rw [Finset.inter_comm] at he
    have h := (G.actual_budget T).1
    omega
  early_ramification := by
    have he := Finset.card_inter_add_card_sdiff (F.marks S) (G.marks T)
    have h := (F.actual_budget S).2
    omega
  late_ramification := by
    have he := Finset.card_inter_add_card_sdiff (G.marks T) (F.marks S)
    rw [Finset.inter_comm] at he
    have h := (G.actual_budget T).2
    have hb : F.b = G.b := by simp [InfinityPoleMap.b, hP]
    omega
  exclusive_budget := hE

/-- The degree window for actual rational maps, not abstract scalar
budgets. The heights and curve normalization are deliberately absent. -/
theorem mapDegreeWindow [CharZero K] (F G : InfinityPoleMap K) (S T : Finset K)
    (hP : F.poles = G.poles)
    (hE : (((F.marks S) \ (G.marks T)).card : ℤ) +
      (((G.marks T) \ (F.marks S)).card : ℤ) ≤ 2 - (F.b : ℤ)) :
    ((S.card : ℤ) - 1) * F.M ≤ (T.card : ℤ) * G.M ∧
    ((T.card : ℤ) - 1) * G.M ≤ (S.card : ℤ) * F.M :=
  (markBudgetOfMaps F G S T hP hE).degreeWindow

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.wronskian_ne_zero
#print axioms Conjectures.Erdos.P931.wronskian_degree_bound
#print axioms Conjectures.Erdos.P931.wronskian_root_loss
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.fiber_local_ramification
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.pole_local_ramification
#print axioms Conjectures.Erdos.P931.InfinityPoleMap.actual_budget
#print axioms Conjectures.Erdos.P931.markBudgetOfMaps

#print axioms Conjectures.Erdos.P931.mapDegreeWindow

