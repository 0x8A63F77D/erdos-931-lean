module
public import Erdos931.FourThree.Case7.Source.FourThreeCase7SourceDefs
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BJoinCore
public import Erdos931.FourThree.Case3.Core.FourThreeCase3SliceCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case7BBatchEntryOK (b i : ℕ) : Bool :=
  case7BEntryCheck ((case7BBatch b).getD i ⟨⟨0,0,0,0,0,0⟩,[]⟩)

theorem case7BBatchValid_of_range (b n : ℕ) (hlen : (case7BBatch b).length = n)
    (h : case7RangeCheck (case7BBatchEntryOK b) 0 n = true) :
    (case7BBatch b).all case7BEntryCheck = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
  have hil : i.val < n := by simpa only [hlen] using i.isLt
  have hc := case7RangeCheck_sound (case7BBatchEntryOK b) 0 n h i.val hil
  have hget : (case7BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩ = e := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  have hd : case7BEntryCheck ((case7BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩) = true := by
    simpa only [Nat.zero_add, case7BBatchEntryOK] using hc
  rw [hget] at hd
  exact hd

theorem case7BTableCover :
    case7BTable = (List.range 12).flatMap case7BBatch := rfl

def case7BKeyPairOK (i j : ℕ) : Bool :=
  if i < j then (case7BKeyBatch i).all (fun k => decide (k ∉ case7BKeyBatch j))
  else true

#print axioms case7BBatchValid_of_range
#print axioms case7BTableCover

end Conjectures.Erdos.P931.FourThree
