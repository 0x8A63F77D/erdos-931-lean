module
public import Erdos931.FourThree.Case7.Support.FourThreeCase7SupportPartG0
public import Erdos931.FourThree.Case7.Support.FourThreeCase7SupportPartG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7ColumnSupport :
    case7LowList.all (fun a => decide (Case7ColumnOK a.1)) = true := by
  simp only [case7LowList, case7Groups, List.flatMap_append, List.all_append, case7ColumnSupportPart0, case7ColumnSupportPart1, case7ColumnSupportPart2, case7ColumnSupportPart3, case7ColumnSupportPart4, case7ColumnSupportPart5, case7ColumnSupportPart6, case7ColumnSupportPart7, case7ColumnSupportPart8, case7ColumnSupportPart9, case7ColumnSupportPart10, case7ColumnSupportPart11, case7ColumnSupportPart12, case7ColumnSupportPart13, case7ColumnSupportPart14, case7ColumnSupportPart15, case7ColumnSupportPart16, case7ColumnSupportPart17, case7ColumnSupportPart18, case7ColumnSupportPart19, case7ColumnSupportPart20, case7ColumnSupportPart21, case7ColumnSupportPart22, Bool.true_and]

theorem case7ColumnOK (i : Fin case7LowList.length) : Case7ColumnOK (case7LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case7ColumnSupport (case7LowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

#print axioms case7ColumnSupport
#print axioms case7ColumnOK

end Conjectures.Erdos.P931.FourThree
