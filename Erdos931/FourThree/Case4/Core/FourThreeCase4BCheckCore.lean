module
public import Erdos931.FourThree.Case4.Source.FourThreeCase4SourceDefs
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BJoinCore
public import Erdos931.FourThree.Case3.Core.FourThreeCase3SliceCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case4BBatchEntryOK (b i : ℕ) : Bool :=
  case4BEntryCheck ((case4BBatch b).getD i ⟨⟨0,0,0,0,0,0⟩,[]⟩)

theorem case4BBatchValid_of_range (b n : ℕ) (hlen : (case4BBatch b).length = n)
    (h : case4RangeCheck (case4BBatchEntryOK b) 0 n = true) :
    (case4BBatch b).all case4BEntryCheck = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
  have hil : i.val < n := by simpa only [hlen] using i.isLt
  have hc := case4RangeCheck_sound (case4BBatchEntryOK b) 0 n h i.val hil
  have hget : (case4BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩ = e := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  have hd : case4BEntryCheck ((case4BBatch b).getD i.val ⟨⟨0,0,0,0,0,0⟩,[]⟩) = true := by
    simpa only [Nat.zero_add, case4BBatchEntryOK] using hc
  rw [hget] at hd
  exact hd

theorem case4BTableCover :
    case4BTable = (List.range 11).flatMap case4BBatch := rfl

def case4BKeyPairOK (i j : ℕ) : Bool :=
  if i < j then (case4BKeyBatch i).all (fun k => decide (k ∉ case4BKeyBatch j))
  else true

#print axioms case4BBatchValid_of_range
#print axioms case4BTableCover

end Conjectures.Erdos.P931.FourThree
