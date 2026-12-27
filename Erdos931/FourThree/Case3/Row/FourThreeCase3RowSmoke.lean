module
public import Erdos931.FourThree.Case3.Source.FourThreeCase3Source

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case3DefaultKey : Case3RowKey := ⟨0, 0, 0, 0, 0, 0⟩

noncomputable def case3RowCheckAt (j : ℕ) : Bool :=
  case3RowOk (case3RowAt.getD j (0, case3DefaultKey))

noncomputable def case3RowSlice (start count : ℕ) : Bool :=
  case3RangeCheck case3RowCheckAt start count

theorem case3PortSlice (start count : ℕ) (bound : start + count ≤ 2202) :
    case3RowSlice start count = true := by
  unfold case3RowSlice case3RangeCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hi : start + j < case3RowAt.length := by rw [case3RowAtLength]; omega
  change case3RowOk (case3RowAt.getD (start+j) (0, case3DefaultKey)) = true
  rw [List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp (show case3RowAt.all case3RowOk = true from case3PortValuesTail0) _ (List.getElem_mem hi)

theorem case3RowSmoke : case3RowSlice 0 20 = true := case3PortSlice 0 20 (by decide)

end Conjectures.Erdos.P931.FourThree
