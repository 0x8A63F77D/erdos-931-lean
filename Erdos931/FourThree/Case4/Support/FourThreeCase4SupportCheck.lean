module
public import Erdos931.FourThree.Case4.Support.FourThreeCase4SupportPartG0
public import Erdos931.FourThree.Case4.Support.FourThreeCase4SupportPartG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4ColumnSupport :
    case4LowList.all (fun a => decide (Case4ColumnOK a.1)) = true := by
  simp only [case4LowList, case4Groups, List.flatMap_append, List.all_append, case4ColumnSupportPart0, case4ColumnSupportPart1, case4ColumnSupportPart2, case4ColumnSupportPart3, case4ColumnSupportPart4, case4ColumnSupportPart5, case4ColumnSupportPart6, case4ColumnSupportPart7, case4ColumnSupportPart8, case4ColumnSupportPart9, case4ColumnSupportPart10, case4ColumnSupportPart11, case4ColumnSupportPart12, case4ColumnSupportPart13, case4ColumnSupportPart14, case4ColumnSupportPart15, case4ColumnSupportPart16, case4ColumnSupportPart17, case4ColumnSupportPart18, case4ColumnSupportPart19, case4ColumnSupportPart20, case4ColumnSupportPart21, case4ColumnSupportPart22, Bool.true_and]

theorem case4ColumnOK (i : Fin case4LowList.length) : Case4ColumnOK (case4LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case4ColumnSupport (case4LowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

#print axioms case4ColumnSupport
#print axioms case4ColumnOK

end Conjectures.Erdos.P931.FourThree
