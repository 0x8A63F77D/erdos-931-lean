module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock42Enum :
    case6RangeCheck case6RowBlockCheck 42 1 = true := by decide +kernel

theorem case6SourceBlock42RowsPart0 : case6RowsForBlock42Part0.all case6RowOk = true := by simp [case6RowsForBlock42Part0]
theorem case6SourceBlock42KeysPart0 :
    case6RowsForBlock42Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock42Part0]

theorem case6SourceBlock42Rows :
    case6RangeCheck case6ActualBlockRowsOK 42 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock42.all case6RowOk) = true
  exact case6SourceBlock42RowsPart0

theorem case6SourceBlock42Keys :
    case6RangeCheck case6ActualBlockKeysOK 42 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock42.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock42KeysPart0

end Conjectures.Erdos.P931.FourThree
