module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case6RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case6RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case6RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case6RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case6RangeCheck f start n = true)
    (h₂ : case6RangeCheck f (start + n) m = true) :
    case6RangeCheck f start (n + m) = true := by
  unfold case6RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case6RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case6RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case6FastBlock (i r m : ℕ) : List ℤ :=
  case6Groups.map (fun g =>
    blockContract 4 i r m g.entries +
    if g.s = 0 ∧ g.t = 0 then
      if r ≤ 16 ∧ 1 ≤ m ∧ 1 ≤ 4 then
        case6TopCoeff * (Nat.choose 16 r : ℤ) * (i : ℤ)^(16 - r) * 4^1 *
          (Nat.choose (4 - 1) (m - 1) : ℤ)
      else 0
    else 0)

theorem case6FastBlock_eq (i r m : ℕ) : case6RawBlock i r m = case6FastBlock i r m := by
  unfold case6RawBlock case6FastBlock case6RawContraction
  simp only [blockContract_spec 4, Int.zero_add]

theorem case6FastBlock_sound (bi : ℕ) (h : case6LookupBlock case6BlockCache bi =
    case6FastBlock (case6BlockParam bi).1 (case6BlockParam bi).2.1 (case6BlockParam bi).2.2) :
    case6BlockOk bi = true := by
  unfold case6BlockOk
  dsimp only
  rw [case6FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case6FastBlock_sound

end Conjectures.Erdos.P931.FourThree
