module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock35Enum :
    case6RangeCheck case6RowBlockCheck 35 1 = true := by decide +kernel

theorem case6SourceBlock35RowsPart0Item0 : case6RowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock35KeysPart0Item0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock35RowsPart0Item1 : case6RowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock35KeysPart0Item1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock35RowsPart0Item2 : case6RowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (by decide +kernel)
theorem case6SourceBlock35KeysPart0Item2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock35RowsPart0Item3 : case6RowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (by decide +kernel)
theorem case6SourceBlock35KeysPart0Item3 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock35RowsPart0 : case6RowsForBlock35Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock35Part0, List.all_cons, List.all_nil, case6SourceBlock35RowsPart0Item0, case6SourceBlock35RowsPart0Item1, case6SourceBlock35RowsPart0Item2, case6SourceBlock35RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock35KeysPart0 :
    case6RowsForBlock35Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock35KeysPart0Item0 (case6BoolAndTrue case6SourceBlock35KeysPart0Item1 (case6BoolAndTrue case6SourceBlock35KeysPart0Item2 (case6BoolAndTrue case6SourceBlock35KeysPart0Item3 rfl))))

theorem case6SourceBlock35Rows :
    case6RangeCheck case6ActualBlockRowsOK 35 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock35.all case6RowOk) = true
  exact case6SourceBlock35RowsPart0

theorem case6SourceBlock35Keys :
    case6RangeCheck case6ActualBlockKeysOK 35 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock35.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock35KeysPart0

end Conjectures.Erdos.P931.FourThree
