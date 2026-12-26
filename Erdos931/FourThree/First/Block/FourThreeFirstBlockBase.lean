module
public import Erdos931.FourThree.First.Core.FourThreeFirstTables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def firstRangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem firstRangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : firstRangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem firstRangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : firstRangeCheck f start n = true)
    (h₂ : firstRangeCheck f (start + n) m = true) :
    firstRangeCheck f start (n + m) = true := by
  unfold firstRangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using firstRangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := firstRangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh
