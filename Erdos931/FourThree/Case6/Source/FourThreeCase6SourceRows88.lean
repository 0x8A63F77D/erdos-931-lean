module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock88Enum :
    case6RangeCheck case6RowBlockCheck 88 1 = true := by decide +kernel

theorem case6SourceBlock88RowsPart0Item0 : case6RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock88KeysPart0Item0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock88RowsPart0Item1 : case6RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (by decide +kernel)
theorem case6SourceBlock88KeysPart0Item1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock88RowsPart0 : case6RowsForBlock88Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock88Part0, List.all_cons, List.all_nil, case6SourceBlock88RowsPart0Item0, case6SourceBlock88RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock88KeysPart0 :
    case6RowsForBlock88Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock88KeysPart0Item0 (case6BoolAndTrue case6SourceBlock88KeysPart0Item1 rfl))

theorem case6SourceBlock88Rows :
    case6RangeCheck case6ActualBlockRowsOK 88 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock88.all case6RowOk) = true
  exact case6SourceBlock88RowsPart0

theorem case6SourceBlock88Keys :
    case6RangeCheck case6ActualBlockKeysOK 88 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock88.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock88KeysPart0

end Conjectures.Erdos.P931.FourThree
