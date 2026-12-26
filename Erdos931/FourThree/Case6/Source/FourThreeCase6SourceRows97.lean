module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock97Enum :
    case6RangeCheck case6RowBlockCheck 97 1 = true := by decide +kernel

theorem case6SourceBlock97RowsPart0 : case6RowsForBlock97Part0.all case6RowOk = true := by simp [case6RowsForBlock97Part0]
theorem case6SourceBlock97KeysPart0 :
    case6RowsForBlock97Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock97Part0]

theorem case6SourceBlock97Rows :
    case6RangeCheck case6ActualBlockRowsOK 97 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock97.all case6RowOk) = true
  exact case6SourceBlock97RowsPart0

theorem case6SourceBlock97Keys :
    case6RangeCheck case6ActualBlockKeysOK 97 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock97.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock97KeysPart0

end Conjectures.Erdos.P931.FourThree
