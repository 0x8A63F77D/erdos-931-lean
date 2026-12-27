module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock42Enum :
    case6RangeCheck case6RowBlockCheck 42 1 = true :=
  case6BoundedRows_check 42 (by decide +kernel)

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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock43Enum :
    case6RangeCheck case6RowBlockCheck 43 1 = true :=
  case6BoundedRows_check 43 (by decide +kernel)

private theorem case6SourceBlock43RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 43) case6BEntry59.2) = true := by decide +kernel

theorem case6SourceBlock43RowsPart0Item0 : case6RowOk ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero case6SourceBlock43RowsPart0Item0_batch)
theorem case6SourceBlock43KeysPart0Item0 : decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock43RowsPart0 : case6RowsForBlock43Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock43Part0, List.all_cons, List.all_nil, case6SourceBlock43RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock43KeysPart0 :
    case6RowsForBlock43Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock43KeysPart0Item0 rfl)

theorem case6SourceBlock43Rows :
    case6RangeCheck case6ActualBlockRowsOK 43 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock43.all case6RowOk) = true
  exact case6SourceBlock43RowsPart0

theorem case6SourceBlock43Keys :
    case6RangeCheck case6ActualBlockKeysOK 43 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock43.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock43KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock44Enum :
    case6RangeCheck case6RowBlockCheck 44 1 = true :=
  case6BoundedRows_check 44 (by decide +kernel)

private theorem case6SourceBlock44RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 44) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 44) case6BEntry60.2)) = true := by decide +kernel

theorem case6SourceBlock44RowsPart0Item0 : case6RowOk ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock44RowsPart0Item0_batch).1)
theorem case6SourceBlock44KeysPart0Item0 : decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock44RowsPart0Item1 : case6RowOk ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock44RowsPart0Item0_batch).2)
theorem case6SourceBlock44KeysPart0Item1 : decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock44RowsPart0 : case6RowsForBlock44Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock44Part0, List.all_cons, List.all_nil, case6SourceBlock44RowsPart0Item0, case6SourceBlock44RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock44KeysPart0 :
    case6RowsForBlock44Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock44KeysPart0Item0 (case6BoolAndTrue case6SourceBlock44KeysPart0Item1 rfl))

theorem case6SourceBlock44Rows :
    case6RangeCheck case6ActualBlockRowsOK 44 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock44.all case6RowOk) = true
  exact case6SourceBlock44RowsPart0

theorem case6SourceBlock44Keys :
    case6RangeCheck case6ActualBlockKeysOK 44 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock44.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock44KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock45Enum :
    case6RangeCheck case6RowBlockCheck 45 1 = true :=
  case6BoundedRows_check 45 (by decide +kernel)

private theorem case6SourceBlock45RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 45) case6BEntry0.2) = true := by decide +kernel

theorem case6SourceBlock45RowsPart0Item0 : case6RowOk ((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((45,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero case6SourceBlock45RowsPart0Item0_batch)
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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock46Enum :
    case6RangeCheck case6RowBlockCheck 46 1 = true :=
  case6BoundedRows_check 46 (by decide +kernel)

theorem case6SourceBlock46RowsPart0 : case6RowsForBlock46Part0.all case6RowOk = true := by simp [case6RowsForBlock46Part0]
theorem case6SourceBlock46KeysPart0 :
    case6RowsForBlock46Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock46Part0]

theorem case6SourceBlock46Rows :
    case6RangeCheck case6ActualBlockRowsOK 46 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock46.all case6RowOk) = true
  exact case6SourceBlock46RowsPart0

theorem case6SourceBlock46Keys :
    case6RangeCheck case6ActualBlockKeysOK 46 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock46.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock46KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock47Enum :
    case6RangeCheck case6RowBlockCheck 47 1 = true :=
  case6BoundedRows_check 47 (by decide +kernel)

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
