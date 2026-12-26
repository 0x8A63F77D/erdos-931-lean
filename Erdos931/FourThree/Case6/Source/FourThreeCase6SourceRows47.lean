module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock47Enum :
    case6RangeCheck case6RowBlockCheck 47 1 = true := by decide +kernel

theorem case6SourceBlock47RowsPart0 : case6RowsForBlock47Part0.all case6RowOk = true := by simp [case6RowsForBlock47Part0]
theorem case6SourceBlock47KeysPart0 :
    case6RowsForBlock47Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock47Part0]

theorem case6SourceBlock47Rows :
    case6RangeCheck case6ActualBlockRowsOK 47 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock47.all case6RowOk) = true
  exact case6SourceBlock47RowsPart0

theorem case6SourceBlock47Keys :
    case6RangeCheck case6ActualBlockKeysOK 47 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock47.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock47KeysPart0

end Conjectures.Erdos.P931.FourThree
