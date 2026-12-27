module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Tables

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A bounded Boolean range check, used for the small kernel-reduction batches. -/
def case2RangeCheck (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun j => f (start + j))

theorem case2RangeCheck_sound (f : ℕ → Bool) (start count : ℕ)
    (h : case2RangeCheck f start count = true) (j : ℕ) (hj : j < count) :
    f (start + j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem case2RangeCheck_join (f : ℕ → Bool) (start n m : ℕ)
    (h₁ : case2RangeCheck f start n = true)
    (h₂ : case2RangeCheck f (start + n) m = true) :
    case2RangeCheck f start (n + m) = true := by
  unfold case2RangeCheck at h₁ h₂ ⊢
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < n
  · simpa [Nat.add_assoc] using case2RangeCheck_sound f start n h₁ j h
  · have hsub : j - n < m := by omega
    have hh := case2RangeCheck_sound f (start + n) m h₂ (j - n) hsub
    have he : start + n + (j - n) = start + j := by omega
    simpa [he] using hh


noncomputable def case2FastBlock (i r m : ℕ) : List ℤ :=
  case2Groups.map (fun g =>
    blockContract 6 i r m g.entries +
    if g.s = 4 ∧ g.t = 0 then
      if r ≤ 19 ∧ 0 ≤ m ∧ 0 ≤ 6 then
        case2TopCoeff * (Nat.choose 19 r : ℤ) * (i : ℤ)^(19 - r) * 4^0 *
          (Nat.choose (6 - 0) (m - 0) : ℤ)
      else 0
    else 0)

theorem case2FastBlock_eq (i r m : ℕ) : case2RawBlock i r m = case2FastBlock i r m := by
  unfold case2RawBlock case2FastBlock case2RawContraction
  simp only [blockContract_spec 6, Int.zero_add]

theorem case2FastBlock_sound (bi : ℕ) (h : case2LookupBlock case2BlockCache bi =
    case2FastBlock (case2BlockParam bi).1 (case2BlockParam bi).2.1 (case2BlockParam bi).2.2) :
    case2BlockOk bi = true := by
  unfold case2BlockOk
  dsimp only
  rw [case2FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms case2FastBlock_sound

theorem case2FastBlock_one (bi : ℕ) (h : case2BlockOk bi = true) :
    case2RangeCheck case2BlockOk bi 1 = true := by
  change (case2BlockOk bi && true) = true
  rw [h]
  rfl

end Conjectures.Erdos.P931.FourThree
