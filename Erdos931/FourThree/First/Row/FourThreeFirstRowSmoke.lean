module
public import Erdos931.FourThree.First.Source.FourThreeFirstSource

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def firstDefaultKey : FirstRowKey := ⟨0, 0, 0, 0, 0, 0⟩

noncomputable def firstRowCheckAt (j : ℕ) : Bool :=
  firstRowOk (firstRowAt.getD j (0, firstDefaultKey))

noncomputable def firstRowSlice (start count : ℕ) : Bool :=
  firstRangeCheck firstRowCheckAt start count

theorem firstPortSlice (start count : ℕ) (bound : start + count ≤ 1208) :
    firstRowSlice start count = true := by
  unfold firstRowSlice firstRangeCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hi : start + j < firstRowAt.length := by rw [firstRowAtLength]; omega
  change firstRowOk (firstRowAt.getD (start+j) (0, firstDefaultKey)) = true
  rw [List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp (show firstRowAt.all firstRowOk = true from firstPortValuesTail0) _ (List.getElem_mem hi)

theorem firstRowSmoke : firstRowSlice 0 101 = true := firstPortSlice 0 101 (by decide)

end Conjectures.Erdos.P931.FourThree
