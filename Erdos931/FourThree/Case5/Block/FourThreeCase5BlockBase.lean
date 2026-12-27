module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case5RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case5RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case5RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case5RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case5RangeCheck f start n = true)
    (h₂ : case5RangeCheck f (start + n) m = true) :
    case5RangeCheck f start (n + m) = true := by
  unfold case5RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case5RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case5RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case5FastBlock (i r m : ℕ) : List ℤ :=
  case5Groups.map (fun g =>
    blockContract 6 i r m g.entries +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 6 then
        case5TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (6 - 0) (m - 0) : ℤ)
      else 0
    else 0)

theorem case5FastBlock_eq (i r m : ℕ) : case5RawBlock i r m = case5FastBlock i r m := by
  unfold case5RawBlock case5FastBlock case5RawContraction
  simp only [blockContract_spec 6, Int.zero_add]

theorem case5FastBlock_sound (bi : ℕ) (h : case5LookupBlock case5BlockCache bi =
    case5FastBlock (case5BlockParam bi).1 (case5BlockParam bi).2.1 (case5BlockParam bi).2.2) :
    case5BlockOk bi = true := by
  unfold case5BlockOk
  dsimp only
  rw [case5FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case5FastBlock_sound

end Conjectures.Erdos.P931.FourThree
