module
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart0
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart1
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart2
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart3
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart4
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart5
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart6
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart7
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart8
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart9
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart10
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart11
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart12
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart13
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart14
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart15
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart16
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart17
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart18
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportPart19

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupport :
    case6LowList.all (fun a => decide (Case6ColumnOK a.1)) = true := by
  simp only [case6LowList,case6Groups,List.flatMap_append,List.all_append,case6ColumnSupportPart0, case6ColumnSupportPart1, case6ColumnSupportPart2, case6ColumnSupportPart3, case6ColumnSupportPart4, case6ColumnSupportPart5, case6ColumnSupportPart6, case6ColumnSupportPart7, case6ColumnSupportPart8, case6ColumnSupportPart9, case6ColumnSupportPart10, case6ColumnSupportPart11, case6ColumnSupportPart12, case6ColumnSupportPart13, case6ColumnSupportPart14, case6ColumnSupportPart15, case6ColumnSupportPart16, case6ColumnSupportPart17, case6ColumnSupportPart18, case6ColumnSupportPart19,Bool.true_and]

theorem case6ColumnOK (i : Fin case6LowList.length) : Case6ColumnOK (case6LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case6ColumnSupport (case6LowList.get i)
    (List.mem_iff_get.mpr ⟨i,rfl⟩))

#print axioms case6ColumnSupport
#print axioms case6ColumnOK

end Conjectures.Erdos.P931.FourThree
