module
public import Erdos931.FourThree.Case5.Source.FourThreeCase5SourceDefs
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BJoinCore
public import Erdos931.FourThree.Case3.Core.FourThreeCase3SliceCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case5BBatchEntryOK (b i : ℕ) : Bool :=
  case5BEntryCheck ((case5BBatch b).getD i ⟨⟨0,0,0,0,0,0⟩,[]⟩)

theorem case5BBatchValid_of_range (b n : ℕ) (hlen : (case5BBatch b).length = n)
    (h : case5RangeCheck (case5BBatchEntryOK b) 0 n = true) :
    (case5BBatch b).all case5BEntryCheck = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
  have hil : i.val < n := by simpa only [hlen] using i.isLt
  have hc := case5RangeCheck_sound (case5BBatchEntryOK b) 0 n h i.val hil
  have hget : (case5BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩ = e := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  have hd : case5BEntryCheck ((case5BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩) = true := by
    simpa only [Nat.zero_add, case5BBatchEntryOK] using hc
  rw [hget] at hd
  exact hd

theorem case5BTableCover :
    case5BTable = (List.range 13).flatMap case5BBatch := rfl

def case5BKeyPairOK (i j : ℕ) : Bool :=
  if i < j then (case5BKeyBatch i).all (fun k => decide (k ∉ case5BKeyBatch j))
  else true

#print axioms case5BBatchValid_of_range
#print axioms case5BTableCover

end Conjectures.Erdos.P931.FourThree
