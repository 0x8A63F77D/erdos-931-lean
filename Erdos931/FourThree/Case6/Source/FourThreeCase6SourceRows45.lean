module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock45Enum :
    case6RangeCheck case6RowBlockCheck 45 1 = true := by decide +kernel

theorem case6SourceBlock45RowsPart0Item0 : case6RowOk ((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock45KeysPart0Item0 : decide (((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock45RowsPart0 : case6RowsForBlock45Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock45Part0, List.all_cons, List.all_nil, case6SourceBlock45RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock45KeysPart0 :
    case6RowsForBlock45Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock45KeysPart0Item0 rfl)

theorem case6SourceBlock45Rows :
    case6RangeCheck case6ActualBlockRowsOK 45 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock45.all case6RowOk) = true
  exact case6SourceBlock45RowsPart0

theorem case6SourceBlock45Keys :
    case6RangeCheck case6ActualBlockKeysOK 45 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock45.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock45KeysPart0

end Conjectures.Erdos.P931.FourThree
