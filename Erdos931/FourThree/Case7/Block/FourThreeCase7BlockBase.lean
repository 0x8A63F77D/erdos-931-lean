module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case7RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case7RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case7RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case7RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case7RangeCheck f start n = true)
    (h₂ : case7RangeCheck f (start + n) m = true) :
    case7RangeCheck f start (n + m) = true := by
  unfold case7RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case7RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case7RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case7FastBlock (i r m : ℕ) : List ℤ :=
  case7Groups.map (fun g =>
    blockContract 5 i r m g.entries +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case7TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0)

theorem case7FastBlock_eq (i r m : ℕ) : case7RawBlock i r m = case7FastBlock i r m := by
  unfold case7RawBlock case7FastBlock case7RawContraction
  simp only [blockContract_spec 5, Int.zero_add]

theorem case7FastBlock_sound (bi : ℕ) (h : case7LookupBlock case7BlockCache bi =
    case7FastBlock (case7BlockParam bi).1 (case7BlockParam bi).2.1 (case7BlockParam bi).2.2) :
    case7BlockOk bi = true := by
  unfold case7BlockOk
  dsimp only
  rw [case7FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case7FastBlock_sound

end Conjectures.Erdos.P931.FourThree
