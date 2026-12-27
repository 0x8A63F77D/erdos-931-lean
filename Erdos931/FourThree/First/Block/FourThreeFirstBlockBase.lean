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

noncomputable def firstFastBlock (i r m : ℕ) : List ℤ :=
  firstGroups.map (fun g =>
    blockContract 6 i r m g.entries +
    if g.s = 7 ∧ g.t = 0 then
      firstTopCoeff * (Nat.choose 17 r : ℤ) * (i : ℤ)^(17 - r) * (Nat.choose 6 m : ℤ)
    else 0)

theorem firstFastBlock_eq (i r m : ℕ) : firstRawBlock i r m = firstFastBlock i r m := by
  unfold firstRawBlock firstFastBlock firstRawContraction
  simp only [blockContract_spec 6, Int.zero_add]

theorem firstFastBlock_sound (bi : ℕ) (h : firstLookupBlock firstBlockCache bi =
    firstFastBlock (firstBlockParam bi).1 (firstBlockParam bi).2.1 (firstBlockParam bi).2.2) :
    firstBlockOk bi = true := by
  unfold firstBlockOk
  dsimp only
  rw [firstFastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms firstFastBlock_sound

theorem firstFastBlock_one (bi : ℕ) (h : firstBlockOk bi = true) :
    firstRangeCheck firstBlockOk bi 1 = true := by
  change (firstBlockOk bi && true) = true
  rw [h]
  rfl
