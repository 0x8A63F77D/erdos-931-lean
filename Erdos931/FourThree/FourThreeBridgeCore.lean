module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem bridgeSumMapAdd {α R : Type*} [AddCommMonoid R]
    (xs : List α) (f g : α → R) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

theorem bridgeFlatMapSum {α β R : Type*} [AddCommMonoid R]
    (xs : List α) (f : α → List β) (g : β → R) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem bridgeFinSumGet {α R : Type*} [AddCommMonoid R]
    (xs : List α) (f : α → R) :
    (∑ gi : Fin xs.length, f (xs.get gi)) = (xs.map f).sum := by
  rw [Fin.sum_univ_def]
  change (List.map (f ∘ xs.get) (List.finRange xs.length)).sum = (xs.map f).sum
  rw [← List.map_map, List.map_get_finRange]

/-- Pass from grouped source data to one finite list and its distinguished
term. All group and top identities are supplied by source-bound checks. -/
theorem bridgeGroupedSum {α β R : Type*} [AddCommMonoid R]
    (groups : List α) (entries : α → List β) (f : β → R)
    (g t : α → R) (top : R)
    (hg : ∀ a ∈ groups, g a = ((entries a).map f).sum + t a)
    (ht : (groups.map t).sum = top) :
    (∑ a : Fin groups.length, g (groups.get a)) =
      (∑ a : Fin (groups.flatMap entries).length, f ((groups.flatMap entries).get a)) + top := by
  rw [bridgeFinSumGet, bridgeFinSumGet]
  have e : groups.map g = groups.map (fun a => ((entries a).map f).sum + t a) :=
    List.map_congr_left hg
  rw [e, bridgeSumMapAdd, ht, bridgeFlatMapSum]

/-- Exact integer witness with one nonzero distinguished coefficient,
normalized over Q. This theorem does not assume a numerical solver. -/
theorem bridgeNormalizeRow {ι : Type*} [Fintype ι]
    (coeff ent : ι → ℤ) (top entTop : ℤ)
    (hTop : top ≠ 0) (h : (∑ k, coeff k * ent k) + top * entTop = 0) :
    (∑ k, ((coeff k : ℚ) / (top : ℚ)) * (ent k : ℚ)) + (entTop : ℚ) = 0 := by
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  have ht : (top : ℚ) ≠ 0 := by exact_mod_cast hTop
  calc
    _ = ((∑ k, (coeff k : ℚ) * (ent k : ℚ)) + (top : ℚ) * (entTop : ℚ)) /
        (top : ℚ) := by
      have hs : (∑ k, ((coeff k : ℚ) / (top : ℚ)) * (ent k : ℚ)) =
          (∑ k, (coeff k : ℚ) * (ent k : ℚ)) / (top : ℚ) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have ht' : (entTop : ℚ) = (top : ℚ) * (entTop : ℚ) / (top : ℚ) := by
        field_simp [ht]
      rw [add_div, ← hs, ← ht']
    _ = 0 := by rw [hq, zero_div]

/-- General exact entry formula; the constants (V,n) are not tied to the
first system. All exponents are natural, with invalid binomial rows
represented by zero as in the actual solver. -/
def bridgeRowEntry (n V i r m : ℕ) (mid : Bool) (x y c f u v s t : ℕ) : ℤ :=
  let p := v / 2
  let η : ℤ := 4 * (i : ℤ)^3 - 20 * (i : ℤ)
  let η8 := η / 8
  let y' : ℤ := if mid then -2 * (y : ℤ) else (y : ℤ)
  if r ≤ u ∧ p ≤ m ∧ f ≤ t ∧ t-f ≤ c ∧ c ≤ s+t-f then
    (Nat.choose u r : ℤ) * (i : ℤ)^(u-r) * 4^p *
      (Nat.choose (V-p) (m-p) : ℤ) * η8^s * (η*η/8)^t *
      (Nat.choose t f : ℤ) * (Nat.choose s (c+f-t) : ℤ) *
      y'^(s+t-c-f) * (x : ℤ)^(n-s-2*t+2*f)
  else 0

#print axioms bridgeGroupedSum
#print axioms bridgeNormalizeRow

end Conjectures.Erdos.P931.FourThree
