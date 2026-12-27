module
public import Erdos931.FourThree.Case2.Source.FourThreeCase2Source

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case2DefaultKey : Case2RowKey := ⟨0, 0, 0, 0, 0, 0⟩

noncomputable def case2RowCheckAt (j : ℕ) : Bool :=
  case2RowOk (case2RowAt.getD j (0, case2DefaultKey))

noncomputable def case2RowSlice (start count : ℕ) : Bool :=
  case2RangeCheck case2RowCheckAt start count

theorem case2PortSlice (start count : ℕ) (bound : start + count ≤ 1226) :
    case2RowSlice start count = true := by
  unfold case2RowSlice case2RangeCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hi : start + j < case2RowAt.length := by rw [case2RowAtLength]; omega
  change case2RowOk (case2RowAt.getD (start+j) (0, case2DefaultKey)) = true
  rw [List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp (show case2RowAt.all case2RowOk = true from case2PortValuesTail0) _ (List.getElem_mem hi)

theorem case2RowSmoke : case2RowSlice 0 101 = true := case2PortSlice 0 101 (by decide)

end Conjectures.Erdos.P931.FourThree
