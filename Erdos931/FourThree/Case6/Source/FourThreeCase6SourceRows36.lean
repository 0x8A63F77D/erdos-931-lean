module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock36Enum :
    case6RangeCheck case6RowBlockCheck 36 1 = true :=
  case6BoundedRows_check 36 (by decide +kernel)

private theorem case6SourceBlock36RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 36) case6BEntry0.2) = true := by decide +kernel

theorem case6SourceBlock36RowsPart0Item0 : case6RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero case6SourceBlock36RowsPart0Item0_batch)
theorem case6SourceBlock36KeysPart0Item0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock36RowsPart0 : case6RowsForBlock36Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock36Part0, List.all_cons, List.all_nil, case6SourceBlock36RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock36KeysPart0 :
    case6RowsForBlock36Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock36KeysPart0Item0 rfl)

theorem case6SourceBlock36Rows :
    case6RangeCheck case6ActualBlockRowsOK 36 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock36.all case6RowOk) = true
  exact case6SourceBlock36RowsPart0

theorem case6SourceBlock36Keys :
    case6RangeCheck case6ActualBlockKeysOK 36 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock36.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock36KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock37Enum :
    case6RangeCheck case6RowBlockCheck 37 1 = true :=
  case6BoundedRows_check 37 (by decide +kernel)

private theorem case6SourceBlock37RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 37) case6BEntry59.2) = true := by decide +kernel

theorem case6SourceBlock37RowsPart0Item0 : case6RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero case6SourceBlock37RowsPart0Item0_batch)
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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock38Enum :
    case6RangeCheck case6RowBlockCheck 38 1 = true :=
  case6BoundedRows_check 38 (by decide +kernel)

private theorem case6SourceBlock38RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 38) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 38) case6BEntry60.2)) = true := by decide +kernel

theorem case6SourceBlock38RowsPart0Item0 : case6RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock38RowsPart0Item0_batch).1)
theorem case6SourceBlock38KeysPart0Item0 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock38RowsPart0Item1 : case6RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock38RowsPart0Item0_batch).2)
theorem case6SourceBlock38KeysPart0Item1 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock38RowsPart0 : case6RowsForBlock38Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock38Part0, List.all_cons, List.all_nil, case6SourceBlock38RowsPart0Item0, case6SourceBlock38RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock38KeysPart0 :
    case6RowsForBlock38Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock38KeysPart0Item0 (case6BoolAndTrue case6SourceBlock38KeysPart0Item1 rfl))

theorem case6SourceBlock38Rows :
    case6RangeCheck case6ActualBlockRowsOK 38 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock38.all case6RowOk) = true
  exact case6SourceBlock38RowsPart0

theorem case6SourceBlock38Keys :
    case6RangeCheck case6ActualBlockKeysOK 38 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock38.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock38KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock39Enum :
    case6RangeCheck case6RowBlockCheck 39 1 = true :=
  case6BoundedRows_check 39 (by decide +kernel)

private theorem case6SourceBlock39RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 39) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 39) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 39) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 39) case6BEntry65.2))) = true := by decide +kernel

theorem case6SourceBlock39RowsPart0Item0 : case6RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock39RowsPart0Item0_batch).1).1)
theorem case6SourceBlock39KeysPart0Item0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock39RowsPart0Item1 : case6RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock39RowsPart0Item0_batch).1).2)
theorem case6SourceBlock39KeysPart0Item1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock39RowsPart0Item2 : case6RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock39RowsPart0Item0_batch).2).1)
theorem case6SourceBlock39KeysPart0Item2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock39RowsPart0Item3 : case6RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock39RowsPart0Item0_batch).2).2)
theorem case6SourceBlock39KeysPart0Item3 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock39RowsPart0 : case6RowsForBlock39Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock39Part0, List.all_cons, List.all_nil, case6SourceBlock39RowsPart0Item0, case6SourceBlock39RowsPart0Item1, case6SourceBlock39RowsPart0Item2, case6SourceBlock39RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock39KeysPart0 :
    case6RowsForBlock39Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock39KeysPart0Item0 (case6BoolAndTrue case6SourceBlock39KeysPart0Item1 (case6BoolAndTrue case6SourceBlock39KeysPart0Item2 (case6BoolAndTrue case6SourceBlock39KeysPart0Item3 rfl))))

theorem case6SourceBlock39Rows :
    case6RangeCheck case6ActualBlockRowsOK 39 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock39.all case6RowOk) = true
  exact case6SourceBlock39RowsPart0

theorem case6SourceBlock39Keys :
    case6RangeCheck case6ActualBlockKeysOK 39 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock39.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock39KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock40Enum :
    case6RangeCheck case6RowBlockCheck 40 1 = true :=
  case6BoundedRows_check 40 (by decide +kernel)

private theorem case6SourceBlock40RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 40) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 40) case6BEntry1.2)) = true := by decide +kernel

theorem case6SourceBlock40RowsPart0Item0 : case6RowOk ((40,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((40,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock40RowsPart0Item0_batch).1)
theorem case6SourceBlock40KeysPart0Item0 : decide (((40,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((40,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock40RowsPart0Item1 : case6RowOk ((40,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((40,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock40RowsPart0Item0_batch).2)
theorem case6SourceBlock40KeysPart0Item1 : decide (((40,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((40,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock40RowsPart0 : case6RowsForBlock40Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock40Part0, List.all_cons, List.all_nil, case6SourceBlock40RowsPart0Item0, case6SourceBlock40RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock40KeysPart0 :
    case6RowsForBlock40Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((40,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock40KeysPart0Item0 (case6BoolAndTrue case6SourceBlock40KeysPart0Item1 rfl))

theorem case6SourceBlock40Rows :
    case6RangeCheck case6ActualBlockRowsOK 40 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock40.all case6RowOk) = true
  exact case6SourceBlock40RowsPart0

theorem case6SourceBlock40Keys :
    case6RangeCheck case6ActualBlockKeysOK 40 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock40.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock40KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock41Enum :
    case6RangeCheck case6RowBlockCheck 41 1 = true :=
  case6BoundedRows_check 41 (by decide +kernel)

theorem case6SourceBlock41RowsPart0 : case6RowsForBlock41Part0.all case6RowOk = true := by simp [case6RowsForBlock41Part0]
theorem case6SourceBlock41KeysPart0 :
    case6RowsForBlock41Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock41Part0]

theorem case6SourceBlock41Rows :
    case6RangeCheck case6ActualBlockRowsOK 41 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock41.all case6RowOk) = true
  exact case6SourceBlock41RowsPart0

theorem case6SourceBlock41Keys :
    case6RangeCheck case6ActualBlockKeysOK 41 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock41.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock41KeysPart0

end Conjectures.Erdos.P931.FourThree
