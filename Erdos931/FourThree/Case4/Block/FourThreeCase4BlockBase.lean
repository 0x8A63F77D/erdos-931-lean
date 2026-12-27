module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case4RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case4RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case4RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case4RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case4RangeCheck f start n = true)
    (h₂ : case4RangeCheck f (start + n) m = true) :
    case4RangeCheck f start (n + m) = true := by
  unfold case4RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case4RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case4RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case4FastBlock (i r m : ℕ) : List ℤ :=
  case4Groups.map (fun g =>
    blockContract 5 i r m g.entries +
    if g.s = 7 ∧ g.t = 0 then
      if r ≤ 23 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case4TopCoeff * (Nat.choose 23 r : ℤ) * (i : ℤ)^(23 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0)

theorem case4FastBlock_eq (i r m : ℕ) : case4RawBlock i r m = case4FastBlock i r m := by
  unfold case4RawBlock case4FastBlock case4RawContraction
  simp only [blockContract_spec 5, Int.zero_add]

theorem case4FastBlock_sound (bi : ℕ) (h : case4LookupBlock case4BlockCache bi =
    case4FastBlock (case4BlockParam bi).1 (case4BlockParam bi).2.1 (case4BlockParam bi).2.2) :
    case4BlockOk bi = true := by
  unfold case4BlockOk
  dsimp only
  rw [case4FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case4FastBlock_sound

end Conjectures.Erdos.P931.FourThree
