module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock63Enum :
    case5RangeCheck case5RowBlockCheck 63 1 = true :=
  case5BoundedRows_check 63 (by decide +kernel)

private theorem case5SourceBlock63RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 63) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 63) case5BEntry1.2)) = true := by decide +kernel

theorem case5SourceBlock63RowsPart0Item0 : case5RowOk ((63,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((63,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock63RowsPart0Item0_batch).1)
theorem case5SourceBlock63KeysPart0Item0 : decide (((63,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((63,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock63RowsPart0Item1 : case5RowOk ((63,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((63,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock63RowsPart0Item0_batch).2)
theorem case5SourceBlock63KeysPart0Item1 : decide (((63,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((63,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock63RowsPart0 : case5RowsForBlock63Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock63Part0, List.all_cons, List.all_nil, case5SourceBlock63RowsPart0Item0, case5SourceBlock63RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock63KeysPart0 :
    case5RowsForBlock63Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((63,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((63,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock63KeysPart0Item0 (case5BoolAndTrue case5SourceBlock63KeysPart0Item1 rfl))

theorem case5SourceBlock63Rows :
    case5RangeCheck case5ActualBlockRowsOK 63 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock63.all case5RowOk) = true
  exact case5SourceBlock63RowsPart0

theorem case5SourceBlock63Keys :
    case5RangeCheck case5ActualBlockKeysOK 63 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock63.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock63KeysPart0


theorem case5SourceBlock64Enum :
    case5RangeCheck case5RowBlockCheck 64 1 = true :=
  case5BoundedRows_check 64 (by decide +kernel)

theorem case5SourceBlock64RowsPart0 : case5RowsForBlock64Part0.all case5RowOk = true := by simp [case5RowsForBlock64Part0]
theorem case5SourceBlock64KeysPart0 :
    case5RowsForBlock64Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock64Part0]

theorem case5SourceBlock64Rows :
    case5RangeCheck case5ActualBlockRowsOK 64 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock64.all case5RowOk) = true
  exact case5SourceBlock64RowsPart0

theorem case5SourceBlock64Keys :
    case5RangeCheck case5ActualBlockKeysOK 64 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock64.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock64KeysPart0


theorem case5SourceBlock65Enum :
    case5RangeCheck case5RowBlockCheck 65 1 = true :=
  case5BoundedRows_check 65 (by decide +kernel)

theorem case5SourceBlock65RowsPart0 : case5RowsForBlock65Part0.all case5RowOk = true := by simp [case5RowsForBlock65Part0]
theorem case5SourceBlock65KeysPart0 :
    case5RowsForBlock65Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock65Part0]

theorem case5SourceBlock65Rows :
    case5RangeCheck case5ActualBlockRowsOK 65 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock65.all case5RowOk) = true
  exact case5SourceBlock65RowsPart0

theorem case5SourceBlock65Keys :
    case5RangeCheck case5ActualBlockKeysOK 65 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock65.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock65KeysPart0


theorem case5SourceBlock66Enum :
    case5RangeCheck case5RowBlockCheck 66 1 = true :=
  case5BoundedRows_check 66 (by decide +kernel)

theorem case5SourceBlock66RowsPart0 : case5RowsForBlock66Part0.all case5RowOk = true := by simp [case5RowsForBlock66Part0]
theorem case5SourceBlock66KeysPart0 :
    case5RowsForBlock66Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock66Part0]

theorem case5SourceBlock66Rows :
    case5RangeCheck case5ActualBlockRowsOK 66 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock66.all case5RowOk) = true
  exact case5SourceBlock66RowsPart0

theorem case5SourceBlock66Keys :
    case5RangeCheck case5ActualBlockKeysOK 66 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock66.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock66KeysPart0


theorem case5SourceBlock67Enum :
    case5RangeCheck case5RowBlockCheck 67 1 = true :=
  case5BoundedRows_check 67 (by decide +kernel)

theorem case5SourceBlock67RowsPart0 : case5RowsForBlock67Part0.all case5RowOk = true := by simp [case5RowsForBlock67Part0]
theorem case5SourceBlock67KeysPart0 :
    case5RowsForBlock67Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock67Part0]

theorem case5SourceBlock67Rows :
    case5RangeCheck case5ActualBlockRowsOK 67 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock67.all case5RowOk) = true
  exact case5SourceBlock67RowsPart0

theorem case5SourceBlock67Keys :
    case5RangeCheck case5ActualBlockKeysOK 67 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock67.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock67KeysPart0


theorem case5SourceBlock68Enum :
    case5RangeCheck case5RowBlockCheck 68 1 = true :=
  case5BoundedRows_check 68 (by decide +kernel)

private theorem case5SourceBlock68RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 68) case5BEntry88.2) = true := by decide +kernel

theorem case5SourceBlock68RowsPart0Item0 : case5RowOk ((68,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((68,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero case5SourceBlock68RowsPart0Item0_batch)
theorem case5SourceBlock68KeysPart0Item0 : decide (((68,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((68,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock68RowsPart0 : case5RowsForBlock68Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock68Part0, List.all_cons, List.all_nil, case5SourceBlock68RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock68KeysPart0 :
    case5RowsForBlock68Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((68,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock68KeysPart0Item0 rfl)

theorem case5SourceBlock68Rows :
    case5RangeCheck case5ActualBlockRowsOK 68 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock68.all case5RowOk) = true
  exact case5SourceBlock68RowsPart0

theorem case5SourceBlock68Keys :
    case5RangeCheck case5ActualBlockKeysOK 68 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock68.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock68KeysPart0


theorem case5SourceBlock69Enum :
    case5RangeCheck case5RowBlockCheck 69 1 = true :=
  case5BoundedRows_check 69 (by decide +kernel)

private theorem case5SourceBlock69RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 69) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 69) case5BEntry89.2)) = true := by decide +kernel

theorem case5SourceBlock69RowsPart0Item0 : case5RowOk ((69,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((69,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock69RowsPart0Item0_batch).1)
theorem case5SourceBlock69KeysPart0Item0 : decide (((69,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((69,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock69RowsPart0Item1 : case5RowOk ((69,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((69,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock69RowsPart0Item0_batch).2)
theorem case5SourceBlock69KeysPart0Item1 : decide (((69,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((69,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock69RowsPart0 : case5RowsForBlock69Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock69Part0, List.all_cons, List.all_nil, case5SourceBlock69RowsPart0Item0, case5SourceBlock69RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock69KeysPart0 :
    case5RowsForBlock69Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((69,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((69,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock69KeysPart0Item0 (case5BoolAndTrue case5SourceBlock69KeysPart0Item1 rfl))

theorem case5SourceBlock69Rows :
    case5RangeCheck case5ActualBlockRowsOK 69 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock69.all case5RowOk) = true
  exact case5SourceBlock69RowsPart0

theorem case5SourceBlock69Keys :
    case5RangeCheck case5ActualBlockKeysOK 69 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock69.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock69KeysPart0


theorem case5SourceBlock70Enum :
    case5RangeCheck case5RowBlockCheck 70 1 = true :=
  case5BoundedRows_check 70 (by decide +kernel)

private theorem case5SourceBlock70RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 70) case5BEntry0.2) = true := by decide +kernel

theorem case5SourceBlock70RowsPart0Item0 : case5RowOk ((70,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((70,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero case5SourceBlock70RowsPart0Item0_batch)
theorem case5SourceBlock70KeysPart0Item0 : decide (((70,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((70,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock70RowsPart0 : case5RowsForBlock70Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock70Part0, List.all_cons, List.all_nil, case5SourceBlock70RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock70KeysPart0 :
    case5RowsForBlock70Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((70,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock70KeysPart0Item0 rfl)

theorem case5SourceBlock70Rows :
    case5RangeCheck case5ActualBlockRowsOK 70 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock70.all case5RowOk) = true
  exact case5SourceBlock70RowsPart0

theorem case5SourceBlock70Keys :
    case5RangeCheck case5ActualBlockKeysOK 70 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock70.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock70KeysPart0


theorem case5SourceBlock71Enum :
    case5RangeCheck case5RowBlockCheck 71 1 = true :=
  case5BoundedRows_check 71 (by decide +kernel)

theorem case5SourceBlock71RowsPart0 : case5RowsForBlock71Part0.all case5RowOk = true := by simp [case5RowsForBlock71Part0]
theorem case5SourceBlock71KeysPart0 :
    case5RowsForBlock71Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock71Part0]

theorem case5SourceBlock71Rows :
    case5RangeCheck case5ActualBlockRowsOK 71 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock71.all case5RowOk) = true
  exact case5SourceBlock71RowsPart0

theorem case5SourceBlock71Keys :
    case5RangeCheck case5ActualBlockKeysOK 71 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock71.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock71KeysPart0


theorem case5SourceBlock72Enum :
    case5RangeCheck case5RowBlockCheck 72 1 = true :=
  case5BoundedRows_check 72 (by decide +kernel)

theorem case5SourceBlock72RowsPart0 : case5RowsForBlock72Part0.all case5RowOk = true := by simp [case5RowsForBlock72Part0]
theorem case5SourceBlock72KeysPart0 :
    case5RowsForBlock72Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock72Part0]

theorem case5SourceBlock72Rows :
    case5RangeCheck case5ActualBlockRowsOK 72 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock72.all case5RowOk) = true
  exact case5SourceBlock72RowsPart0

theorem case5SourceBlock72Keys :
    case5RangeCheck case5ActualBlockKeysOK 72 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock72.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock72KeysPart0


theorem case5SourceBlock73Enum :
    case5RangeCheck case5RowBlockCheck 73 1 = true :=
  case5BoundedRows_check 73 (by decide +kernel)

theorem case5SourceBlock73RowsPart0 : case5RowsForBlock73Part0.all case5RowOk = true := by simp [case5RowsForBlock73Part0]
theorem case5SourceBlock73KeysPart0 :
    case5RowsForBlock73Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock73Part0]

theorem case5SourceBlock73Rows :
    case5RangeCheck case5ActualBlockRowsOK 73 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock73.all case5RowOk) = true
  exact case5SourceBlock73RowsPart0

theorem case5SourceBlock73Keys :
    case5RangeCheck case5ActualBlockKeysOK 73 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock73.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock73KeysPart0


theorem case5SourceBlock74Enum :
    case5RangeCheck case5RowBlockCheck 74 1 = true :=
  case5BoundedRows_check 74 (by decide +kernel)

theorem case5SourceBlock74RowsPart0 : case5RowsForBlock74Part0.all case5RowOk = true := by simp [case5RowsForBlock74Part0]
theorem case5SourceBlock74KeysPart0 :
    case5RowsForBlock74Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock74Part0]

theorem case5SourceBlock74Rows :
    case5RangeCheck case5ActualBlockRowsOK 74 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock74.all case5RowOk) = true
  exact case5SourceBlock74RowsPart0

theorem case5SourceBlock74Keys :
    case5RangeCheck case5ActualBlockKeysOK 74 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock74.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock74KeysPart0


theorem case5SourceBlock75Enum :
    case5RangeCheck case5RowBlockCheck 75 1 = true :=
  case5BoundedRows_check 75 (by decide +kernel)

theorem case5SourceBlock75RowsPart0 : case5RowsForBlock75Part0.all case5RowOk = true := by simp [case5RowsForBlock75Part0]
theorem case5SourceBlock75KeysPart0 :
    case5RowsForBlock75Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock75Part0]

theorem case5SourceBlock75Rows :
    case5RangeCheck case5ActualBlockRowsOK 75 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock75.all case5RowOk) = true
  exact case5SourceBlock75RowsPart0

theorem case5SourceBlock75Keys :
    case5RangeCheck case5ActualBlockKeysOK 75 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock75.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock75KeysPart0


theorem case5SourceBlock76Enum :
    case5RangeCheck case5RowBlockCheck 76 1 = true :=
  case5BoundedRows_check 76 (by decide +kernel)

private theorem case5SourceBlock76RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 76) case5BEntry88.2) = true := by decide +kernel

theorem case5SourceBlock76RowsPart0Item0 : case5RowOk ((76,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((76,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero case5SourceBlock76RowsPart0Item0_batch)
theorem case5SourceBlock76KeysPart0Item0 : decide (((76,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((76,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock76RowsPart0 : case5RowsForBlock76Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock76Part0, List.all_cons, List.all_nil, case5SourceBlock76RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock76KeysPart0 :
    case5RowsForBlock76Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((76,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock76KeysPart0Item0 rfl)

theorem case5SourceBlock76Rows :
    case5RangeCheck case5ActualBlockRowsOK 76 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock76.all case5RowOk) = true
  exact case5SourceBlock76RowsPart0

theorem case5SourceBlock76Keys :
    case5RangeCheck case5ActualBlockKeysOK 76 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock76.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock76KeysPart0


theorem case5SourceBlock77Enum :
    case5RangeCheck case5RowBlockCheck 77 1 = true :=
  case5BoundedRows_check 77 (by decide +kernel)

private theorem case5SourceBlock77RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart0Item0 : case5RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart0Item0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock77RowsPart0Item1 : case5RowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart0Item1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock77RowsPart0Item2 : case5RowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart0Item2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock77RowsPart0Item3 : case5RowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart0Item3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock77RowsPart0 : case5RowsForBlock77Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part0, List.all_cons, List.all_nil, case5SourceBlock77RowsPart0Item0, case5SourceBlock77RowsPart0Item1, case5SourceBlock77RowsPart0Item2, case5SourceBlock77RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart0 :
    case5RowsForBlock77Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart0Item0 (case5BoolAndTrue case5SourceBlock77KeysPart0Item1 (case5BoolAndTrue case5SourceBlock77KeysPart0Item2 (case5BoolAndTrue case5SourceBlock77KeysPart0Item3 rfl))))

theorem case5SourceBlock77RowsPart1Item0 : case5RowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart1Item0 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock77RowsPart1Item1 : case5RowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart1Item1 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock77RowsPart1Item2 : case5RowOk ((77,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart1Item2 : decide (((77,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock77RowsPart1Item3 : case5RowOk ((77,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart1Item3 : decide (((77,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock77RowsPart1 : case5RowsForBlock77Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part1, List.all_cons, List.all_nil, case5SourceBlock77RowsPart1Item0, case5SourceBlock77RowsPart1Item1, case5SourceBlock77RowsPart1Item2, case5SourceBlock77RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart1 :
    case5RowsForBlock77Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart1Item0 (case5BoolAndTrue case5SourceBlock77KeysPart1Item1 (case5BoolAndTrue case5SourceBlock77KeysPart1Item2 (case5BoolAndTrue case5SourceBlock77KeysPart1Item3 rfl))))

private theorem case5SourceBlock77RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry184.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry185.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry186.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry187.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry189.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry191.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart2Item0 : case5RowOk ((77,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart2Item0 : decide (((77,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184 (by decide))

theorem case5SourceBlock77RowsPart2Item1 : case5RowOk ((77,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry185 case5BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart2Item1 : decide (((77,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry185 case5BEntryMem185 (by decide))

theorem case5SourceBlock77RowsPart2Item2 : case5RowOk ((77,⟨3,0,1,1,10,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry186 case5BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart2Item2 : decide (((77,⟨3,0,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry186 case5BEntryMem186 (by decide))

theorem case5SourceBlock77RowsPart2Item3 : case5RowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart2Item3 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock77RowsPart2 : case5RowsForBlock77Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part2, List.all_cons, List.all_nil, case5SourceBlock77RowsPart2Item0, case5SourceBlock77RowsPart2Item1, case5SourceBlock77RowsPart2Item2, case5SourceBlock77RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart2 :
    case5RowsForBlock77Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart2Item0 (case5BoolAndTrue case5SourceBlock77KeysPart2Item1 (case5BoolAndTrue case5SourceBlock77KeysPart2Item2 (case5BoolAndTrue case5SourceBlock77KeysPart2Item3 rfl))))

theorem case5SourceBlock77RowsPart3Item0 : case5RowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart3Item0 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock77RowsPart3Item1 : case5RowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart3Item1 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock77RowsPart3Item2 : case5RowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart3Item2 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock77RowsPart3Item3 : case5RowOk ((77,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart3Item3 : decide (((77,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock77RowsPart3 : case5RowsForBlock77Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part3, List.all_cons, List.all_nil, case5SourceBlock77RowsPart3Item0, case5SourceBlock77RowsPart3Item1, case5SourceBlock77RowsPart3Item2, case5SourceBlock77RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart3 :
    case5RowsForBlock77Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart3Item0 (case5BoolAndTrue case5SourceBlock77KeysPart3Item1 (case5BoolAndTrue case5SourceBlock77KeysPart3Item2 (case5BoolAndTrue case5SourceBlock77KeysPart3Item3 rfl))))

private theorem case5SourceBlock77RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry192.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry193.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry194.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry195.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry199.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart4Item0 : case5RowOk ((77,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart4Item0 : decide (((77,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock77RowsPart4Item1 : case5RowOk ((77,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart4Item1 : decide (((77,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193 (by decide))

theorem case5SourceBlock77RowsPart4Item2 : case5RowOk ((77,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry194 case5BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart4Item2 : decide (((77,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry194 case5BEntryMem194 (by decide))

theorem case5SourceBlock77RowsPart4Item3 : case5RowOk ((77,⟨3,0,1,1,8,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry195 case5BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart4Item3 : decide (((77,⟨3,0,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry195 case5BEntryMem195 (by decide))

theorem case5SourceBlock77RowsPart4 : case5RowsForBlock77Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part4, List.all_cons, List.all_nil, case5SourceBlock77RowsPart4Item0, case5SourceBlock77RowsPart4Item1, case5SourceBlock77RowsPart4Item2, case5SourceBlock77RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart4 :
    case5RowsForBlock77Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart4Item0 (case5BoolAndTrue case5SourceBlock77KeysPart4Item1 (case5BoolAndTrue case5SourceBlock77KeysPart4Item2 (case5BoolAndTrue case5SourceBlock77KeysPart4Item3 rfl))))

theorem case5SourceBlock77RowsPart5Item0 : case5RowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart5Item0 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock77RowsPart5Item1 : case5RowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart5Item1 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock77RowsPart5Item2 : case5RowOk ((77,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart5Item2 : decide (((77,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock77RowsPart5Item3 : case5RowOk ((77,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart5Item3 : decide (((77,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock77RowsPart5 : case5RowsForBlock77Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part5, List.all_cons, List.all_nil, case5SourceBlock77RowsPart5Item0, case5SourceBlock77RowsPart5Item1, case5SourceBlock77RowsPart5Item2, case5SourceBlock77RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart5 :
    case5RowsForBlock77Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart5Item0 (case5BoolAndTrue case5SourceBlock77KeysPart5Item1 (case5BoolAndTrue case5SourceBlock77KeysPart5Item2 (case5BoolAndTrue case5SourceBlock77KeysPart5Item3 rfl))))

private theorem case5SourceBlock77RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry200.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry201.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry202.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry203.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry204.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry205.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry206.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry207.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart6Item0 : case5RowOk ((77,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart6Item0 : decide (((77,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200 (by decide))

theorem case5SourceBlock77RowsPart6Item1 : case5RowOk ((77,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry201 case5BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart6Item1 : decide (((77,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry201 case5BEntryMem201 (by decide))

theorem case5SourceBlock77RowsPart6Item2 : case5RowOk ((77,⟨3,0,1,1,6,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry202 case5BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart6Item2 : decide (((77,⟨3,0,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry202 case5BEntryMem202 (by decide))

theorem case5SourceBlock77RowsPart6Item3 : case5RowOk ((77,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart6Item3 : decide (((77,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock77RowsPart6 : case5RowsForBlock77Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part6, List.all_cons, List.all_nil, case5SourceBlock77RowsPart6Item0, case5SourceBlock77RowsPart6Item1, case5SourceBlock77RowsPart6Item2, case5SourceBlock77RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart6 :
    case5RowsForBlock77Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart6Item0 (case5BoolAndTrue case5SourceBlock77KeysPart6Item1 (case5BoolAndTrue case5SourceBlock77KeysPart6Item2 (case5BoolAndTrue case5SourceBlock77KeysPart6Item3 rfl))))

theorem case5SourceBlock77RowsPart7Item0 : case5RowOk ((77,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart7Item0 : decide (((77,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock77RowsPart7Item1 : case5RowOk ((77,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart7Item1 : decide (((77,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205 (by decide))

theorem case5SourceBlock77RowsPart7Item2 : case5RowOk ((77,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry206 case5BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart7Item2 : decide (((77,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry206 case5BEntryMem206 (by decide))

theorem case5SourceBlock77RowsPart7Item3 : case5RowOk ((77,⟨3,0,1,1,4,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry207 case5BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart7Item3 : decide (((77,⟨3,0,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry207 case5BEntryMem207 (by decide))

theorem case5SourceBlock77RowsPart7 : case5RowsForBlock77Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part7, List.all_cons, List.all_nil, case5SourceBlock77RowsPart7Item0, case5SourceBlock77RowsPart7Item1, case5SourceBlock77RowsPart7Item2, case5SourceBlock77RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart7 :
    case5RowsForBlock77Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart7Item0 (case5BoolAndTrue case5SourceBlock77KeysPart7Item1 (case5BoolAndTrue case5SourceBlock77KeysPart7Item2 (case5BoolAndTrue case5SourceBlock77KeysPart7Item3 rfl))))

private theorem case5SourceBlock77RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry208.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry209.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry210.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry211.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry215.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart8Item0 : case5RowOk ((77,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart8Item0 : decide (((77,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208 (by decide))

theorem case5SourceBlock77RowsPart8Item1 : case5RowOk ((77,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry209 case5BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart8Item1 : decide (((77,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry209 case5BEntryMem209 (by decide))

theorem case5SourceBlock77RowsPart8Item2 : case5RowOk ((77,⟨3,0,1,1,2,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry210 case5BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart8Item2 : decide (((77,⟨3,0,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry210 case5BEntryMem210 (by decide))

theorem case5SourceBlock77RowsPart8Item3 : case5RowOk ((77,⟨3,0,1,1,0,5⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry211 case5BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart8Item3 : decide (((77,⟨3,0,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry211 case5BEntryMem211 (by decide))

theorem case5SourceBlock77RowsPart8 : case5RowsForBlock77Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part8, List.all_cons, List.all_nil, case5SourceBlock77RowsPart8Item0, case5SourceBlock77RowsPart8Item1, case5SourceBlock77RowsPart8Item2, case5SourceBlock77RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart8 :
    case5RowsForBlock77Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart8Item0 (case5BoolAndTrue case5SourceBlock77KeysPart8Item1 (case5BoolAndTrue case5SourceBlock77KeysPart8Item2 (case5BoolAndTrue case5SourceBlock77KeysPart8Item3 rfl))))

theorem case5SourceBlock77RowsPart9Item0 : case5RowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart9Item0 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock77RowsPart9Item1 : case5RowOk ((77,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart9Item1 : decide (((77,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock77RowsPart9Item2 : case5RowOk ((77,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart9Item2 : decide (((77,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock77RowsPart9Item3 : case5RowOk ((77,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart9Item3 : decide (((77,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock77RowsPart9 : case5RowsForBlock77Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part9, List.all_cons, List.all_nil, case5SourceBlock77RowsPart9Item0, case5SourceBlock77RowsPart9Item1, case5SourceBlock77RowsPart9Item2, case5SourceBlock77RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart9 :
    case5RowsForBlock77Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart9Item0 (case5BoolAndTrue case5SourceBlock77KeysPart9Item1 (case5BoolAndTrue case5SourceBlock77KeysPart9Item2 (case5BoolAndTrue case5SourceBlock77KeysPart9Item3 rfl))))

private theorem case5SourceBlock77RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry216.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry217.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry218.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry219.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry220.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry221.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry222.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry223.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart10Item0 : case5RowOk ((77,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart10Item0 : decide (((77,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216 (by decide))

theorem case5SourceBlock77RowsPart10Item1 : case5RowOk ((77,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart10Item1 : decide (((77,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217 (by decide))

theorem case5SourceBlock77RowsPart10Item2 : case5RowOk ((77,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry218 case5BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart10Item2 : decide (((77,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry218 case5BEntryMem218 (by decide))

theorem case5SourceBlock77RowsPart10Item3 : case5RowOk ((77,⟨3,0,1,2,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry219 case5BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart10Item3 : decide (((77,⟨3,0,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry219 case5BEntryMem219 (by decide))

theorem case5SourceBlock77RowsPart10 : case5RowsForBlock77Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part10, List.all_cons, List.all_nil, case5SourceBlock77RowsPart10Item0, case5SourceBlock77RowsPart10Item1, case5SourceBlock77RowsPart10Item2, case5SourceBlock77RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart10 :
    case5RowsForBlock77Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart10Item0 (case5BoolAndTrue case5SourceBlock77KeysPart10Item1 (case5BoolAndTrue case5SourceBlock77KeysPart10Item2 (case5BoolAndTrue case5SourceBlock77KeysPart10Item3 rfl))))

theorem case5SourceBlock77RowsPart11Item0 : case5RowOk ((77,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart11Item0 : decide (((77,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock77RowsPart11Item1 : case5RowOk ((77,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart11Item1 : decide (((77,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock77RowsPart11Item2 : case5RowOk ((77,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart11Item2 : decide (((77,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222 (by decide))

theorem case5SourceBlock77RowsPart11Item3 : case5RowOk ((77,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart11Item3 : decide (((77,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223 (by decide))

theorem case5SourceBlock77RowsPart11 : case5RowsForBlock77Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part11, List.all_cons, List.all_nil, case5SourceBlock77RowsPart11Item0, case5SourceBlock77RowsPart11Item1, case5SourceBlock77RowsPart11Item2, case5SourceBlock77RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart11 :
    case5RowsForBlock77Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart11Item0 (case5BoolAndTrue case5SourceBlock77KeysPart11Item1 (case5BoolAndTrue case5SourceBlock77KeysPart11Item2 (case5BoolAndTrue case5SourceBlock77KeysPart11Item3 rfl))))

private theorem case5SourceBlock77RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry224.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry225.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry226.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry227.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry228.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry229.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry230.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry231.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart12Item0 : case5RowOk ((77,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry224 case5BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart12Item0 : decide (((77,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry224 case5BEntryMem224 (by decide))

theorem case5SourceBlock77RowsPart12Item1 : case5RowOk ((77,⟨3,0,1,2,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry225 case5BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart12Item1 : decide (((77,⟨3,0,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry225 case5BEntryMem225 (by decide))

theorem case5SourceBlock77RowsPart12Item2 : case5RowOk ((77,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart12Item2 : decide (((77,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226 (by decide))

theorem case5SourceBlock77RowsPart12Item3 : case5RowOk ((77,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart12Item3 : decide (((77,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227 (by decide))

theorem case5SourceBlock77RowsPart12 : case5RowsForBlock77Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part12, List.all_cons, List.all_nil, case5SourceBlock77RowsPart12Item0, case5SourceBlock77RowsPart12Item1, case5SourceBlock77RowsPart12Item2, case5SourceBlock77RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart12 :
    case5RowsForBlock77Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart12Item0 (case5BoolAndTrue case5SourceBlock77KeysPart12Item1 (case5BoolAndTrue case5SourceBlock77KeysPart12Item2 (case5BoolAndTrue case5SourceBlock77KeysPart12Item3 rfl))))

theorem case5SourceBlock77RowsPart13Item0 : case5RowOk ((77,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry228 case5BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart13Item0 : decide (((77,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry228 case5BEntryMem228 (by decide))

theorem case5SourceBlock77RowsPart13Item1 : case5RowOk ((77,⟨3,0,1,2,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry229 case5BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart13Item1 : decide (((77,⟨3,0,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry229 case5BEntryMem229 (by decide))

theorem case5SourceBlock77RowsPart13Item2 : case5RowOk ((77,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry230 case5BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart13Item2 : decide (((77,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry230 case5BEntryMem230 (by decide))

theorem case5SourceBlock77RowsPart13Item3 : case5RowOk ((77,⟨3,0,1,2,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry231 case5BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart13Item3 : decide (((77,⟨3,0,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry231 case5BEntryMem231 (by decide))

theorem case5SourceBlock77RowsPart13 : case5RowsForBlock77Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part13, List.all_cons, List.all_nil, case5SourceBlock77RowsPart13Item0, case5SourceBlock77RowsPart13Item1, case5SourceBlock77RowsPart13Item2, case5SourceBlock77RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart13 :
    case5RowsForBlock77Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart13Item0 (case5BoolAndTrue case5SourceBlock77KeysPart13Item1 (case5BoolAndTrue case5SourceBlock77KeysPart13Item2 (case5BoolAndTrue case5SourceBlock77KeysPart13Item3 rfl))))

private theorem case5SourceBlock77RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry232.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry233.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry234.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry235.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry236.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry237.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry238.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry239.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart14Item0 : case5RowOk ((77,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart14Item0 : decide (((77,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232 (by decide))

theorem case5SourceBlock77RowsPart14Item1 : case5RowOk ((77,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart14Item1 : decide (((77,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233 (by decide))

theorem case5SourceBlock77RowsPart14Item2 : case5RowOk ((77,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart14Item2 : decide (((77,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234 (by decide))

theorem case5SourceBlock77RowsPart14Item3 : case5RowOk ((77,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry235 case5BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart14Item3 : decide (((77,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry235 case5BEntryMem235 (by decide))

theorem case5SourceBlock77RowsPart14 : case5RowsForBlock77Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part14, List.all_cons, List.all_nil, case5SourceBlock77RowsPart14Item0, case5SourceBlock77RowsPart14Item1, case5SourceBlock77RowsPart14Item2, case5SourceBlock77RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart14 :
    case5RowsForBlock77Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart14Item0 (case5BoolAndTrue case5SourceBlock77KeysPart14Item1 (case5BoolAndTrue case5SourceBlock77KeysPart14Item2 (case5BoolAndTrue case5SourceBlock77KeysPart14Item3 rfl))))

theorem case5SourceBlock77RowsPart15Item0 : case5RowOk ((77,⟨3,0,1,3,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry236 case5BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart15Item0 : decide (((77,⟨3,0,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry236 case5BEntryMem236 (by decide))

theorem case5SourceBlock77RowsPart15Item1 : case5RowOk ((77,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart15Item1 : decide (((77,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237 (by decide))

theorem case5SourceBlock77RowsPart15Item2 : case5RowOk ((77,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry238 case5BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart15Item2 : decide (((77,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry238 case5BEntryMem238 (by decide))

theorem case5SourceBlock77RowsPart15Item3 : case5RowOk ((77,⟨3,0,1,3,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry239 case5BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart15Item3 : decide (((77,⟨3,0,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry239 case5BEntryMem239 (by decide))

theorem case5SourceBlock77RowsPart15 : case5RowsForBlock77Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part15, List.all_cons, List.all_nil, case5SourceBlock77RowsPart15Item0, case5SourceBlock77RowsPart15Item1, case5SourceBlock77RowsPart15Item2, case5SourceBlock77RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart15 :
    case5RowsForBlock77Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart15Item0 (case5BoolAndTrue case5SourceBlock77KeysPart15Item1 (case5BoolAndTrue case5SourceBlock77KeysPart15Item2 (case5BoolAndTrue case5SourceBlock77KeysPart15Item3 rfl))))

private theorem case5SourceBlock77RowsPart16Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry240.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry241.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry242.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry243.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry244.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry245.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry246.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry247.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart16Item0 : case5RowOk ((77,⟨3,0,1,3,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry240 case5BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart16Item0 : decide (((77,⟨3,0,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry240 case5BEntryMem240 (by decide))

theorem case5SourceBlock77RowsPart16Item1 : case5RowOk ((77,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry241 case5BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart16Item1 : decide (((77,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry241 case5BEntryMem241 (by decide))

theorem case5SourceBlock77RowsPart16Item2 : case5RowOk ((77,⟨3,0,1,4,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry242 case5BEntryMem242
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart16Item2 : decide (((77,⟨3,0,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry242 case5BEntryMem242 (by decide))

theorem case5SourceBlock77RowsPart16Item3 : case5RowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart16Item3 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock77RowsPart16 : case5RowsForBlock77Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part16, List.all_cons, List.all_nil, case5SourceBlock77RowsPart16Item0, case5SourceBlock77RowsPart16Item1, case5SourceBlock77RowsPart16Item2, case5SourceBlock77RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart16 :
    case5RowsForBlock77Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart16Item0 (case5BoolAndTrue case5SourceBlock77KeysPart16Item1 (case5BoolAndTrue case5SourceBlock77KeysPart16Item2 (case5BoolAndTrue case5SourceBlock77KeysPart16Item3 rfl))))

theorem case5SourceBlock77RowsPart17Item0 : case5RowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart17Item0 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock77RowsPart17Item1 : case5RowOk ((77,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart17Item1 : decide (((77,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock77RowsPart17Item2 : case5RowOk ((77,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart17Item2 : decide (((77,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246 (by decide))

theorem case5SourceBlock77RowsPart17Item3 : case5RowOk ((77,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart16Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart17Item3 : decide (((77,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247 (by decide))

theorem case5SourceBlock77RowsPart17 : case5RowsForBlock77Part17.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part17, List.all_cons, List.all_nil, case5SourceBlock77RowsPart17Item0, case5SourceBlock77RowsPart17Item1, case5SourceBlock77RowsPart17Item2, case5SourceBlock77RowsPart17Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart17 :
    case5RowsForBlock77Part17.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart17Item0 (case5BoolAndTrue case5SourceBlock77KeysPart17Item1 (case5BoolAndTrue case5SourceBlock77KeysPart17Item2 (case5BoolAndTrue case5SourceBlock77KeysPart17Item3 rfl))))

private theorem case5SourceBlock77RowsPart18Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry248.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry249.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry250.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry251.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry252.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry253.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry254.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry255.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart18Item0 : case5RowOk ((77,⟨3,0,2,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry248 case5BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart18Item0 : decide (((77,⟨3,0,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry248 case5BEntryMem248 (by decide))

theorem case5SourceBlock77RowsPart18Item1 : case5RowOk ((77,⟨3,0,2,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry249 case5BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart18Item1 : decide (((77,⟨3,0,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry249 case5BEntryMem249 (by decide))

theorem case5SourceBlock77RowsPart18Item2 : case5RowOk ((77,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart18Item2 : decide (((77,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock77RowsPart18Item3 : case5RowOk ((77,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart18Item3 : decide (((77,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251 (by decide))

theorem case5SourceBlock77RowsPart18 : case5RowsForBlock77Part18.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part18, List.all_cons, List.all_nil, case5SourceBlock77RowsPart18Item0, case5SourceBlock77RowsPart18Item1, case5SourceBlock77RowsPart18Item2, case5SourceBlock77RowsPart18Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart18 :
    case5RowsForBlock77Part18.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart18Item0 (case5BoolAndTrue case5SourceBlock77KeysPart18Item1 (case5BoolAndTrue case5SourceBlock77KeysPart18Item2 (case5BoolAndTrue case5SourceBlock77KeysPart18Item3 rfl))))

theorem case5SourceBlock77RowsPart19Item0 : case5RowOk ((77,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart19Item0 : decide (((77,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252 (by decide))

theorem case5SourceBlock77RowsPart19Item1 : case5RowOk ((77,⟨3,0,2,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry253 case5BEntryMem253
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart19Item1 : decide (((77,⟨3,0,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry253 case5BEntryMem253 (by decide))

theorem case5SourceBlock77RowsPart19Item2 : case5RowOk ((77,⟨3,0,2,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry254 case5BEntryMem254
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart19Item2 : decide (((77,⟨3,0,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry254 case5BEntryMem254 (by decide))

theorem case5SourceBlock77RowsPart19Item3 : case5RowOk ((77,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart18Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart19Item3 : decide (((77,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255 (by decide))

theorem case5SourceBlock77RowsPart19 : case5RowsForBlock77Part19.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part19, List.all_cons, List.all_nil, case5SourceBlock77RowsPart19Item0, case5SourceBlock77RowsPart19Item1, case5SourceBlock77RowsPart19Item2, case5SourceBlock77RowsPart19Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart19 :
    case5RowsForBlock77Part19.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart19Item0 (case5BoolAndTrue case5SourceBlock77KeysPart19Item1 (case5BoolAndTrue case5SourceBlock77KeysPart19Item2 (case5BoolAndTrue case5SourceBlock77KeysPart19Item3 rfl))))

private theorem case5SourceBlock77RowsPart20Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry256.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry257.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry258.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry259.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry260.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry261.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry262.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry263.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart20Item0 : case5RowOk ((77,⟨3,0,2,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry256 case5BEntryMem256
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart20Item0 : decide (((77,⟨3,0,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry256 case5BEntryMem256 (by decide))

theorem case5SourceBlock77RowsPart20Item1 : case5RowOk ((77,⟨3,0,2,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry257 case5BEntryMem257
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart20Item1 : decide (((77,⟨3,0,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry257 case5BEntryMem257 (by decide))

theorem case5SourceBlock77RowsPart20Item2 : case5RowOk ((77,⟨3,0,2,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry258 case5BEntryMem258
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart20Item2 : decide (((77,⟨3,0,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry258 case5BEntryMem258 (by decide))

theorem case5SourceBlock77RowsPart20Item3 : case5RowOk ((77,⟨3,0,2,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry259 case5BEntryMem259
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart20Item3 : decide (((77,⟨3,0,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry259 case5BEntryMem259 (by decide))

theorem case5SourceBlock77RowsPart20 : case5RowsForBlock77Part20.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part20, List.all_cons, List.all_nil, case5SourceBlock77RowsPart20Item0, case5SourceBlock77RowsPart20Item1, case5SourceBlock77RowsPart20Item2, case5SourceBlock77RowsPart20Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart20 :
    case5RowsForBlock77Part20.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart20Item0 (case5BoolAndTrue case5SourceBlock77KeysPart20Item1 (case5BoolAndTrue case5SourceBlock77KeysPart20Item2 (case5BoolAndTrue case5SourceBlock77KeysPart20Item3 rfl))))

theorem case5SourceBlock77RowsPart21Item0 : case5RowOk ((77,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry260 case5BEntryMem260
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart21Item0 : decide (((77,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry260 case5BEntryMem260 (by decide))

theorem case5SourceBlock77RowsPart21Item1 : case5RowOk ((77,⟨3,0,3,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry261 case5BEntryMem261
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart21Item1 : decide (((77,⟨3,0,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry261 case5BEntryMem261 (by decide))

theorem case5SourceBlock77RowsPart21Item2 : case5RowOk ((77,⟨3,0,3,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry262 case5BEntryMem262
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart21Item2 : decide (((77,⟨3,0,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry262 case5BEntryMem262 (by decide))

theorem case5SourceBlock77RowsPart21Item3 : case5RowOk ((77,⟨3,0,3,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,0,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry263 case5BEntryMem263
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart20Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart21Item3 : decide (((77,⟨3,0,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,0,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry263 case5BEntryMem263 (by decide))

theorem case5SourceBlock77RowsPart21 : case5RowsForBlock77Part21.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part21, List.all_cons, List.all_nil, case5SourceBlock77RowsPart21Item0, case5SourceBlock77RowsPart21Item1, case5SourceBlock77RowsPart21Item2, case5SourceBlock77RowsPart21Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart21 :
    case5RowsForBlock77Part21.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,0,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart21Item0 (case5BoolAndTrue case5SourceBlock77KeysPart21Item1 (case5BoolAndTrue case5SourceBlock77KeysPart21Item2 (case5BoolAndTrue case5SourceBlock77KeysPart21Item3 rfl))))

private theorem case5SourceBlock77RowsPart22Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock77RowsPart22Item0 : case5RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).1).1).1)
theorem case5SourceBlock77KeysPart22Item0 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock77RowsPart22Item1 : case5RowOk ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).1).1).2)
theorem case5SourceBlock77KeysPart22Item1 : decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock77RowsPart22Item2 : case5RowOk ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).1).2).1)
theorem case5SourceBlock77KeysPart22Item2 : decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock77RowsPart22Item3 : case5RowOk ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).1).2).2)
theorem case5SourceBlock77KeysPart22Item3 : decide (((77,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock77RowsPart22 : case5RowsForBlock77Part22.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part22, List.all_cons, List.all_nil, case5SourceBlock77RowsPart22Item0, case5SourceBlock77RowsPart22Item1, case5SourceBlock77RowsPart22Item2, case5SourceBlock77RowsPart22Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart22 :
    case5RowsForBlock77Part22.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart22Item0 (case5BoolAndTrue case5SourceBlock77KeysPart22Item1 (case5BoolAndTrue case5SourceBlock77KeysPart22Item2 (case5BoolAndTrue case5SourceBlock77KeysPart22Item3 rfl))))

theorem case5SourceBlock77RowsPart23Item0 : case5RowOk ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).2).1).1)
theorem case5SourceBlock77KeysPart23Item0 : decide (((77,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock77RowsPart23Item1 : case5RowOk ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).2).1).2)
theorem case5SourceBlock77KeysPart23Item1 : decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock77RowsPart23Item2 : case5RowOk ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).2).2).1)
theorem case5SourceBlock77KeysPart23Item2 : decide (((77,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock77RowsPart23Item3 : case5RowOk ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock77RowsPart22Item0_batch).2).2).2)
theorem case5SourceBlock77KeysPart23Item3 : decide (((77,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock77RowsPart23 : case5RowsForBlock77Part23.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part23, List.all_cons, List.all_nil, case5SourceBlock77RowsPart23Item0, case5SourceBlock77RowsPart23Item1, case5SourceBlock77RowsPart23Item2, case5SourceBlock77RowsPart23Item3, Bool.true_and]

theorem case5SourceBlock77KeysPart23 :
    case5RowsForBlock77Part23.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart23Item0 (case5BoolAndTrue case5SourceBlock77KeysPart23Item1 (case5BoolAndTrue case5SourceBlock77KeysPart23Item2 (case5BoolAndTrue case5SourceBlock77KeysPart23Item3 rfl))))

private theorem case5SourceBlock77RowsPart24Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 77) case5BEntry273.2)) = true := by decide +kernel

theorem case5SourceBlock77RowsPart24Item0 : case5RowOk ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock77RowsPart24Item0_batch).1)
theorem case5SourceBlock77KeysPart24Item0 : decide (((77,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock77RowsPart24Item1 : case5RowOk ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock77RowsPart24Item0_batch).2)
theorem case5SourceBlock77KeysPart24Item1 : decide (((77,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((77,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock77RowsPart24 : case5RowsForBlock77Part24.all case5RowOk = true := by
  simp only [case5RowsForBlock77Part24, List.all_cons, List.all_nil, case5SourceBlock77RowsPart24Item0, case5SourceBlock77RowsPart24Item1, Bool.true_and]

theorem case5SourceBlock77KeysPart24 :
    case5RowsForBlock77Part24.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((77,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((77,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock77KeysPart24Item0 (case5BoolAndTrue case5SourceBlock77KeysPart24Item1 rfl))

theorem case5SourceBlock77Rows :
    case5RangeCheck case5ActualBlockRowsOK 77 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock77.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart24 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart24 p hPart24
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock77RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock77RowsPart0 p hp

theorem case5SourceBlock77Keys :
    case5RangeCheck case5ActualBlockKeysOK 77 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock77.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock77 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart24 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart24 p hPart24
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock77KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock77KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
