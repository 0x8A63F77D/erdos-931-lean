module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case3RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case3RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case3RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case3RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case3RangeCheck f start n = true)
    (h₂ : case3RangeCheck f (start + n) m = true) :
    case3RangeCheck f start (n + m) = true := by
  unfold case3RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case3RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case3RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case3FastBlock (i r m : ℕ) : List ℤ :=
  case3Groups.map (fun g =>
    blockContract 5 i r m g.entries +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 22 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case3TopCoeff * (Nat.choose 22 r : ℤ) * (i : ℤ)^(22 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0)

theorem case3FastBlock_eq (i r m : ℕ) : case3RawBlock i r m = case3FastBlock i r m := by
  unfold case3RawBlock case3FastBlock case3RawContraction
  simp only [blockContract_spec 5, Int.zero_add]

theorem case3FastBlock_sound (bi : ℕ) (h : case3LookupBlock case3BlockCache bi =
    case3FastBlock (case3BlockParam bi).1 (case3BlockParam bi).2.1 (case3BlockParam bi).2.2) :
    case3BlockOk bi = true := by
  unfold case3BlockOk
  dsimp only
  rw [case3FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case3FastBlock_sound

theorem case3FastBlock_one (bi : ℕ) (h : case3BlockOk bi = true) :
    case3RangeCheck case3BlockOk bi 1 = true := by
  change (case3BlockOk bi && true) = true
  rw [h]
  rfl

end Conjectures.Erdos.P931.FourThree
