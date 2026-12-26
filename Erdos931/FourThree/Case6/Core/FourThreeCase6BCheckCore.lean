module
public import Erdos931.FourThree.Case6.Source.FourThreeCase6SourceDefs
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BJoinCore
public import Erdos931.FourThree.Case3.Core.FourThreeCase3SliceCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case6BBatchEntryOK (b i : ℕ) : Bool :=
  case6BEntryCheck ((case6BBatch b).getD i ⟨⟨0,0,0,0,0,0⟩,[]⟩)

theorem case6BBatchValid_of_range (b n : ℕ) (hlen : (case6BBatch b).length=n)
    (h : case6RangeCheck (case6BBatchEntryOK b) 0 n = true) :
    (case6BBatch b).all case6BEntryCheck = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
  have hil : i.val < n := by simpa only [hlen] using i.isLt
  have hc := case6RangeCheck_sound (case6BBatchEntryOK b) 0 n h i.val hil
  have hget : (case6BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩ = e := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  have hd : case6BEntryCheck
      ((case6BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩) = true := by
    simpa only [Nat.zero_add,case6BBatchEntryOK] using hc
  rw [hget] at hd
  exact hd

theorem case6BTableCover :
    case6BTable = (List.range 9).flatMap case6BBatch := rfl

def case6BKeyPairOK (i j : ℕ) : Bool :=
  if i < j then (case6BKeyBatch i).all (fun k => decide (k ∉ case6BKeyBatch j))
  else true

#print axioms case6BBatchValid_of_range
#print axioms case6BTableCover
end Conjectures.Erdos.P931.FourThree
