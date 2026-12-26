module
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Orders and the divisor budget on the parameter line

Unlike the arithmetic `MarkBudget`, the objects in this file are actual
rational functions and polynomial root multiplicities. For nonzero rational
functions we obtain the signed finite orders, the order at infinity, and
the degree of the divisor (also for a rational differential). The formula
for an arbitrary nonzero fraction ensures that cancelling common factors
does not change a local order. The final lemma supplies the exact local
derivative loss at a root in characteristic zero.

No curve normalization, surface inequality, or height theorem is assumed.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

/-- Finite order of a rational function at `a`. Use only for nonzero functions. -/
def finiteOrder (f : RatFunc K) (a : K) : ℤ :=
  (rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom

/-- Order at the point at infinity, in the parameter `1/t`. -/
def infinityOrder (f : RatFunc K) : ℤ := -f.intDegree

/-- The finite support may be taken directly from the reduced fraction. -/
def finiteSupport (f : RatFunc K) : Finset K := by
  classical
  exact f.num.roots.toFinset ∪ f.denom.roots.toFinset

theorem finiteOrder_of_fraction (a : K) (f : RatFunc K)
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hf : f ≠ 0)
    (h : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    finiteOrder f a = (rootMultiplicity a p : ℤ) - rootMultiplicity a q := by
  have he := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr h
  have hm := congrArg (rootMultiplicity a) he
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf) hq),
    rootMultiplicity_mul (mul_ne_zero hp f.denom_ne_zero)] at hm
  unfold finiteOrder
  omega

theorem finiteOrder_mul (a : K) {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) :
    finiteOrder (f * g) a = finiteOrder f a + finiteOrder g a := by
  have hm := congrArg (rootMultiplicity a) (RatFunc.num_denom_mul f g)
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero (mul_ne_zero hf hg))
      (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)),
    rootMultiplicity_mul (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero
      (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))
      (f * g).denom_ne_zero),
    rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg))] at hm
  unfold finiteOrder
  omega

theorem infinityOrder_mul {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) :
    infinityOrder (f * g) = infinityOrder f + infinityOrder g := by
  simp only [infinityOrder, RatFunc.intDegree_mul hf hg, neg_add]

theorem finiteOrder_eq_zero_outside (f : RatFunc K) (a : K)
    (ha : a ∉ finiteSupport f) : finiteOrder f a = 0 := by
  classical
  have hn : a ∉ f.num.roots := by
    intro h
    exact ha (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
  have hd : a ∉ f.denom.roots := by
    intro h
    exact ha (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
  unfold finiteOrder
  rw [← count_roots, ← count_roots, Multiset.count_eq_zero_of_notMem hn,
    Multiset.count_eq_zero_of_notMem hd]
  simp

theorem rootMultiplicity_sum [IsAlgClosed K] (p : K[X]) (S : Finset K)
    (hS : ∀ a ∈ p.roots, a ∈ S) :
    ∑ a ∈ S, rootMultiplicity a p = p.natDegree := by
  classical
  simp only [← count_roots]
  rw [Multiset.sum_count_eq_card hS, IsAlgClosed.card_roots_eq_natDegree]

/-- Sum of finite orders is the signed difference of degrees. This applies
to *any* finite superset of the finite support, so unrelated marked points
can be adjoined without changing the sum. -/
theorem finiteOrder_sum [IsAlgClosed K] (f : RatFunc K) (S : Finset K)
    (hS : finiteSupport f ⊆ S) :
    ∑ a ∈ S, finiteOrder f a = f.intDegree := by
  classical
  have hn : ∀ a ∈ f.num.roots, a ∈ S := by
    intro a ha
    exact hS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ha))
  have hd : ∀ a ∈ f.denom.roots, a ∈ S := by
    intro a ha
    exact hS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
  have en := rootMultiplicity_sum f.num S hn
  have ed := rootMultiplicity_sum f.denom S hd
  simp only [finiteOrder, Finset.sum_sub_distrib, RatFunc.intDegree]
  have en' : (∑ a ∈ S, (rootMultiplicity a f.num : ℤ)) = (f.num.natDegree : ℤ) := by exact_mod_cast en
  have ed' : (∑ a ∈ S, (rootMultiplicity a f.denom : ℤ)) = (f.denom.natDegree : ℤ) := by exact_mod_cast ed
  rw [en', ed']

/-- Every nonzero rational function has divisor degree zero on P¹. -/
theorem divisor_sum [IsAlgClosed K] (f : RatFunc K) (_hf : f ≠ 0)
    (S : Finset K) (hS : finiteSupport f ⊆ S) :
    (∑ a ∈ S, finiteOrder f a) + infinityOrder f = 0 := by
  rw [finiteOrder_sum f S hS, infinityOrder, add_neg_cancel]

/-- The coefficient `f` of a rational differential `f dt` has the same
finite orders; at infinity `dt = -u⁻² du` supplies the extra -2. The
identity used in the nonzero auxiliary differential argument is thus an
exact sum, not an abstract ramification hypothesis. -/
theorem differential_divisor_sum [IsAlgClosed K] (f : RatFunc K) (hf : f ≠ 0)
    (S : Finset K) (hS : finiteSupport f ⊆ S) :
    (∑ a ∈ S, finiteOrder f a) + (infinityOrder f - 2) = -2 := by
  have h := divisor_sum f hf S hS
  omega

/-- Local derivative loss at a positive-multiplicity root. Characteristic
zero is essential: the leading factor is the nonzero integer `n+1`. -/
theorem rootMultiplicity_derivative_at_root [CharZero K] {p : K[X]}
    (hp : p ≠ 0) (a : K) (hm : 0 < rootMultiplicity a p) :
    rootMultiplicity a p.derivative = rootMultiplicity a p - 1 := by
  obtain ⟨q, hq, hqnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hqeval : q.eval a ≠ 0 := by
    intro he
    exact hqnd (dvd_iff_isRoot.mpr he)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, rootMultiplicity a p = n + 1 := ⟨rootMultiplicity a p - 1, by omega⟩
  let L : K[X] := X - C a
  let R : K[X] := C ((n : K) + 1) * q + L * q.derivative
  have hR : R.eval a ≠ 0 := by
    simp only [R, L, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hqeval
  have hR0 : R ≠ 0 := by
    intro he
    exact hR (by rw [he, eval_zero])
  have hRmult : rootMultiplicity a R = 0 :=
    rootMultiplicity_eq_zero (show ¬ R.IsRoot a from hR)
  have hL : L ≠ 0 := X_sub_C_ne_zero a
  have hder : p.derivative = L ^ n * R := by
    rw [hq, hn, derivative_mul, derivative_pow_succ, derivative_X_sub_C, mul_one]
    change C ((n : K) + 1) * L ^ n * q + L ^ (n + 1) * q.derivative = L ^ n * R
    rw [pow_succ]
    unfold R
    ring
  rw [hder, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hL) hR0), hRmult, add_zero, hn]
  have hpow : rootMultiplicity a (L ^ n) = n := by
    classical
    rw [← count_roots, roots_pow]
    change (n • (X - C a : K[X]).roots).count a = n
    rw [roots_X_sub_C]
    simp
  rw [hpow]
  omega

/-- In the polynomial/single-pole model each finite label has a full
fiber of degree `p.natDegree`, counting multiplicity. -/
theorem polynomialFiber_degree [IsAlgClosed K] [DecidableEq K] (p : K[X]) (c : K) :
    ∑ a ∈ (p - C c).roots.toFinset, rootMultiplicity a (p - C c) = p.natDegree := by
  rw [rootMultiplicity_sum (p - C c) _ (fun _ ha => Multiset.mem_toFinset.mpr ha)]
  exact natDegree_sub_C

/-- A finite fiber consumes exactly its degree minus its distinct-point
count from the derivative root budget. This is the local ramification
identity underlying `MarkBudget` for a polynomial parameterization. -/
theorem polynomialFiber_ramification [IsAlgClosed K] [CharZero K] [DecidableEq K] (p : K[X])
    (c : K) (hp : p.natDegree ≠ 0) :
    (∑ a ∈ (p - C c).roots.toFinset, rootMultiplicity a p.derivative) +
      (p - C c).roots.toFinset.card = p.natDegree := by
  have hq : p - C c ≠ 0 := by
    intro h
    have hd := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at hd
    exact hp hd
  have hlocal (a : K) (ha : a ∈ (p - C c).roots.toFinset) :
      rootMultiplicity a p.derivative + 1 = rootMultiplicity a (p - C c) := by
    have hr := (rootMultiplicity_pos hq).mpr
      ((mem_roots hq).mp (Multiset.mem_toFinset.mp ha))
    have hm := rootMultiplicity_derivative_at_root hq a hr
    rw [derivative_sub, derivative_C, sub_zero] at hm
    omega
  calc
    _ = ∑ a ∈ (p - C c).roots.toFinset, (rootMultiplicity a p.derivative + 1) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = ∑ a ∈ (p - C c).roots.toFinset, rootMultiplicity a (p - C c) :=
      Finset.sum_congr rfl hlocal
    _ = p.natDegree := polynomialFiber_degree p c

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.finiteOrder_of_fraction
#print axioms Conjectures.Erdos.P931.finiteOrder_mul
#print axioms Conjectures.Erdos.P931.infinityOrder_mul
#print axioms Conjectures.Erdos.P931.finiteOrder_eq_zero_outside
#print axioms Conjectures.Erdos.P931.rootMultiplicity_sum
#print axioms Conjectures.Erdos.P931.finiteOrder_sum
#print axioms Conjectures.Erdos.P931.divisor_sum
#print axioms Conjectures.Erdos.P931.differential_divisor_sum
#print axioms Conjectures.Erdos.P931.rootMultiplicity_derivative_at_root

#print axioms Conjectures.Erdos.P931.polynomialFiber_degree
#print axioms Conjectures.Erdos.P931.polynomialFiber_ramification

