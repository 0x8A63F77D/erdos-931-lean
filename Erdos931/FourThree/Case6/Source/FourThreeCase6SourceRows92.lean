module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock92Enum :
    case6RangeCheck case6RowBlockCheck 92 1 = true := by decide +kernel

theorem case6SourceBlock92RowsPart0 : case6RowsForBlock92Part0.all case6RowOk = true := by simp [case6RowsForBlock92Part0]
theorem case6SourceBlock92KeysPart0 :
    case6RowsForBlock92Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock92Part0]

theorem case6SourceBlock92Rows :
    case6RangeCheck case6ActualBlockRowsOK 92 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock92.all case6RowOk) = true
  exact case6SourceBlock92RowsPart0

theorem case6SourceBlock92Keys :
    case6RangeCheck case6ActualBlockKeysOK 92 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock92.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock92KeysPart0

end Conjectures.Erdos.P931.FourThree
