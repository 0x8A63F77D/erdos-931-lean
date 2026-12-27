module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock136Enum :
    case7RangeCheck case7RowBlockCheck 136 1 = true :=
  case7BoundedRows_check 136 (by decide +kernel)

private theorem case7SourceBlock136RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 136) case7BEntry225.2) = true := by decide +kernel

theorem case7SourceBlock136RowsPart0Item0 : case7RowOk ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero case7SourceBlock136RowsPart0Item0_batch)
theorem case7SourceBlock136KeysPart0Item0 : decide (((136,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock136RowsPart0 : case7RowsForBlock136Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock136Part0, List.all_cons, List.all_nil, case7SourceBlock136RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock136KeysPart0 :
    case7RowsForBlock136Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((136,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock136KeysPart0Item0 rfl)

theorem case7SourceBlock136Rows :
    case7RangeCheck case7ActualBlockRowsOK 136 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock136.all case7RowOk) = true
  exact case7SourceBlock136RowsPart0

theorem case7SourceBlock136Keys :
    case7RangeCheck case7ActualBlockKeysOK 136 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock136.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock136KeysPart0


theorem case7SourceBlock137Enum :
    case7RangeCheck case7RowBlockCheck 137 1 = true :=
  case7BoundedRows_check 137 (by decide +kernel)

private theorem case7SourceBlock137RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 137) case7BEntry225.2) && (sparseRow (case7LookupBlock case7BlockCache 137) case7BEntry226.2)) = true := by decide +kernel

theorem case7SourceBlock137RowsPart0Item0 : case7RowOk ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock137RowsPart0Item0_batch).1)
theorem case7SourceBlock137KeysPart0Item0 : decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock137RowsPart0Item1 : case7RowOk ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock137RowsPart0Item0_batch).2)
theorem case7SourceBlock137KeysPart0Item1 : decide (((137,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock137RowsPart0 : case7RowsForBlock137Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock137Part0, List.all_cons, List.all_nil, case7SourceBlock137RowsPart0Item0, case7SourceBlock137RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock137KeysPart0 :
    case7RowsForBlock137Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((137,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock137KeysPart0Item0 (case7BoolAndTrue case7SourceBlock137KeysPart0Item1 rfl))

theorem case7SourceBlock137Rows :
    case7RangeCheck case7ActualBlockRowsOK 137 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock137.all case7RowOk) = true
  exact case7SourceBlock137RowsPart0

theorem case7SourceBlock137Keys :
    case7RangeCheck case7ActualBlockKeysOK 137 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock137.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock137KeysPart0


theorem case7SourceBlock138Enum :
    case7RangeCheck case7RowBlockCheck 138 1 = true :=
  case7BoundedRows_check 138 (by decide +kernel)

theorem case7SourceBlock138RowsPart0 : case7RowsForBlock138Part0.all case7RowOk = true := by simp [case7RowsForBlock138Part0]
theorem case7SourceBlock138KeysPart0 :
    case7RowsForBlock138Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock138Part0]

theorem case7SourceBlock138Rows :
    case7RangeCheck case7ActualBlockRowsOK 138 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock138.all case7RowOk) = true
  exact case7SourceBlock138RowsPart0

theorem case7SourceBlock138Keys :
    case7RangeCheck case7ActualBlockKeysOK 138 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock138.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock138KeysPart0


theorem case7SourceBlock139Enum :
    case7RangeCheck case7RowBlockCheck 139 1 = true :=
  case7BoundedRows_check 139 (by decide +kernel)

theorem case7SourceBlock139RowsPart0 : case7RowsForBlock139Part0.all case7RowOk = true := by simp [case7RowsForBlock139Part0]
theorem case7SourceBlock139KeysPart0 :
    case7RowsForBlock139Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock139Part0]

theorem case7SourceBlock139Rows :
    case7RangeCheck case7ActualBlockRowsOK 139 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock139.all case7RowOk) = true
  exact case7SourceBlock139RowsPart0

theorem case7SourceBlock139Keys :
    case7RangeCheck case7ActualBlockKeysOK 139 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock139.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock139KeysPart0


theorem case7SourceBlock140Enum :
    case7RangeCheck case7RowBlockCheck 140 1 = true :=
  case7BoundedRows_check 140 (by decide +kernel)

theorem case7SourceBlock140RowsPart0 : case7RowsForBlock140Part0.all case7RowOk = true := by simp [case7RowsForBlock140Part0]
theorem case7SourceBlock140KeysPart0 :
    case7RowsForBlock140Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock140Part0]

theorem case7SourceBlock140Rows :
    case7RangeCheck case7ActualBlockRowsOK 140 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock140.all case7RowOk) = true
  exact case7SourceBlock140RowsPart0

theorem case7SourceBlock140Keys :
    case7RangeCheck case7ActualBlockKeysOK 140 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock140.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock140KeysPart0


theorem case7SourceBlock141Enum :
    case7RangeCheck case7RowBlockCheck 141 1 = true :=
  case7BoundedRows_check 141 (by decide +kernel)

theorem case7SourceBlock141RowsPart0 : case7RowsForBlock141Part0.all case7RowOk = true := by simp [case7RowsForBlock141Part0]
theorem case7SourceBlock141KeysPart0 :
    case7RowsForBlock141Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock141Part0]

theorem case7SourceBlock141Rows :
    case7RangeCheck case7ActualBlockRowsOK 141 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock141.all case7RowOk) = true
  exact case7SourceBlock141RowsPart0

theorem case7SourceBlock141Keys :
    case7RangeCheck case7ActualBlockKeysOK 141 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock141.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock141KeysPart0


theorem case7SourceBlock142Enum :
    case7RangeCheck case7RowBlockCheck 142 1 = true :=
  case7BoundedRows_check 142 (by decide +kernel)

theorem case7SourceBlock142RowsPart0 : case7RowsForBlock142Part0.all case7RowOk = true := by simp [case7RowsForBlock142Part0]
theorem case7SourceBlock142KeysPart0 :
    case7RowsForBlock142Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock142Part0]

theorem case7SourceBlock142Rows :
    case7RangeCheck case7ActualBlockRowsOK 142 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock142.all case7RowOk) = true
  exact case7SourceBlock142RowsPart0

theorem case7SourceBlock142Keys :
    case7RangeCheck case7ActualBlockKeysOK 142 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock142.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock142KeysPart0


theorem case7SourceBlock143Enum :
    case7RangeCheck case7RowBlockCheck 143 1 = true :=
  case7BoundedRows_check 143 (by decide +kernel)

private theorem case7SourceBlock143RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 143) case7BEntry225.2) = true := by decide +kernel

theorem case7SourceBlock143RowsPart0Item0 : case7RowOk ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero case7SourceBlock143RowsPart0Item0_batch)
theorem case7SourceBlock143KeysPart0Item0 : decide (((143,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock143RowsPart0 : case7RowsForBlock143Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock143Part0, List.all_cons, List.all_nil, case7SourceBlock143RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock143KeysPart0 :
    case7RowsForBlock143Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((143,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock143KeysPart0Item0 rfl)

theorem case7SourceBlock143Rows :
    case7RangeCheck case7ActualBlockRowsOK 143 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock143.all case7RowOk) = true
  exact case7SourceBlock143RowsPart0

theorem case7SourceBlock143Keys :
    case7RangeCheck case7ActualBlockKeysOK 143 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock143.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock143KeysPart0

end Conjectures.Erdos.P931.FourThree
