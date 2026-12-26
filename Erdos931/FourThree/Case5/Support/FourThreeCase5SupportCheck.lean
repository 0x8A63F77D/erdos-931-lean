module
public import Erdos931.FourThree.Case5.Support.FourThreeCase5SupportPartG0
public import Erdos931.FourThree.Case5.Support.FourThreeCase5SupportPartG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5ColumnSupport :
    case5LowList.all (fun a => decide (Case5ColumnOK a.1)) = true := by
  simp only [case5LowList, case5Groups, List.flatMap_append, List.all_append, case5ColumnSupportPart0, case5ColumnSupportPart1, case5ColumnSupportPart2, case5ColumnSupportPart3, case5ColumnSupportPart4, case5ColumnSupportPart5, case5ColumnSupportPart6, case5ColumnSupportPart7, case5ColumnSupportPart8, case5ColumnSupportPart9, case5ColumnSupportPart10, case5ColumnSupportPart11, case5ColumnSupportPart12, case5ColumnSupportPart13, case5ColumnSupportPart14, case5ColumnSupportPart15, case5ColumnSupportPart16, case5ColumnSupportPart17, Bool.true_and]

theorem case5ColumnOK (i : Fin case5LowList.length) : Case5ColumnOK (case5LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case5ColumnSupport (case5LowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

#print axioms case5ColumnSupport
#print axioms case5ColumnOK

end Conjectures.Erdos.P931.FourThree
