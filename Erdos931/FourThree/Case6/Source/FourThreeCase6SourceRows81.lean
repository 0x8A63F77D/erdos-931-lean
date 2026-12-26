module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock81Enum :
    case6RangeCheck case6RowBlockCheck 81 1 = true := by decide +kernel

theorem case6SourceBlock81RowsPart0Item0 : case6RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (by decide +kernel)
theorem case6SourceBlock81KeysPart0Item0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock81RowsPart0Item1 : case6RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (by decide +kernel)
theorem case6SourceBlock81KeysPart0Item1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock81RowsPart0Item2 : case6RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (by decide +kernel)
theorem case6SourceBlock81KeysPart0Item2 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock81RowsPart0 : case6RowsForBlock81Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock81Part0, List.all_cons, List.all_nil, case6SourceBlock81RowsPart0Item0, case6SourceBlock81RowsPart0Item1, case6SourceBlock81RowsPart0Item2, Bool.true_and]

theorem case6SourceBlock81KeysPart0 :
    case6RowsForBlock81Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock81KeysPart0Item0 (case6BoolAndTrue case6SourceBlock81KeysPart0Item1 (case6BoolAndTrue case6SourceBlock81KeysPart0Item2 rfl)))

theorem case6SourceBlock81Rows :
    case6RangeCheck case6ActualBlockRowsOK 81 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock81.all case6RowOk) = true
  exact case6SourceBlock81RowsPart0

theorem case6SourceBlock81Keys :
    case6RangeCheck case6ActualBlockKeysOK 81 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock81.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock81KeysPart0

end Conjectures.Erdos.P931.FourThree
