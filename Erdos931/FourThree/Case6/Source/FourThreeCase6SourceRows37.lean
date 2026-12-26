module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock37Enum :
    case6RangeCheck case6RowBlockCheck 37 1 = true := by decide +kernel

theorem case6SourceBlock37RowsPart0Item0 : case6RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock37KeysPart0Item0 : decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock37RowsPart0 : case6RowsForBlock37Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock37Part0, List.all_cons, List.all_nil, case6SourceBlock37RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock37KeysPart0 :
    case6RowsForBlock37Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock37KeysPart0Item0 rfl)

theorem case6SourceBlock37Rows :
    case6RangeCheck case6ActualBlockRowsOK 37 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock37.all case6RowOk) = true
  exact case6SourceBlock37RowsPart0

theorem case6SourceBlock37Keys :
    case6RangeCheck case6ActualBlockKeysOK 37 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock37.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock37KeysPart0

end Conjectures.Erdos.P931.FourThree
