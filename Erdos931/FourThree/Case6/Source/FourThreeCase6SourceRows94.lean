module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock94Enum :
    case6RangeCheck case6RowBlockCheck 94 1 = true := by decide +kernel

theorem case6SourceBlock94RowsPart0Item0 : case6RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock94KeysPart0Item0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock94RowsPart0Item1 : case6RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock94KeysPart0Item1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock94RowsPart0 : case6RowsForBlock94Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock94Part0, List.all_cons, List.all_nil, case6SourceBlock94RowsPart0Item0, case6SourceBlock94RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock94KeysPart0 :
    case6RowsForBlock94Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock94KeysPart0Item0 (case6BoolAndTrue case6SourceBlock94KeysPart0Item1 rfl))

theorem case6SourceBlock94Rows :
    case6RangeCheck case6ActualBlockRowsOK 94 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock94.all case6RowOk) = true
  exact case6SourceBlock94RowsPart0

theorem case6SourceBlock94Keys :
    case6RangeCheck case6ActualBlockKeysOK 94 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock94.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock94KeysPart0

end Conjectures.Erdos.P931.FourThree
