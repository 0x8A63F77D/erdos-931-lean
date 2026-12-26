module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock46Enum :
    case6RangeCheck case6RowBlockCheck 46 1 = true := by decide +kernel

theorem case6SourceBlock46RowsPart0 : case6RowsForBlock46Part0.all case6RowOk = true := by simp [case6RowsForBlock46Part0]
theorem case6SourceBlock46KeysPart0 :
    case6RowsForBlock46Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock46Part0]

theorem case6SourceBlock46Rows :
    case6RangeCheck case6ActualBlockRowsOK 46 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock46.all case6RowOk) = true
  exact case6SourceBlock46RowsPart0

theorem case6SourceBlock46Keys :
    case6RangeCheck case6ActualBlockKeysOK 46 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock46.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock46KeysPart0

end Conjectures.Erdos.P931.FourThree
