module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock140Enum :
    case5RangeCheck case5RowBlockCheck 140 1 = true :=
  case5BoundedRows_check 140 (by decide +kernel)

private theorem case5SourceBlock140RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 140) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 140) case5BEntry177.2)) = true := by decide +kernel

theorem case5SourceBlock140RowsPart0Item0 : case5RowOk ((140,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((140,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock140RowsPart0Item0_batch).1)
theorem case5SourceBlock140KeysPart0Item0 : decide (((140,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((140,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock140RowsPart0Item1 : case5RowOk ((140,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((140,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock140RowsPart0Item0_batch).2)
theorem case5SourceBlock140KeysPart0Item1 : decide (((140,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((140,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock140RowsPart0 : case5RowsForBlock140Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock140Part0, List.all_cons, List.all_nil, case5SourceBlock140RowsPart0Item0, case5SourceBlock140RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock140KeysPart0 :
    case5RowsForBlock140Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((140,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((140,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock140KeysPart0Item0 (case5BoolAndTrue case5SourceBlock140KeysPart0Item1 rfl))

theorem case5SourceBlock140Rows :
    case5RangeCheck case5ActualBlockRowsOK 140 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock140.all case5RowOk) = true
  exact case5SourceBlock140RowsPart0

theorem case5SourceBlock140Keys :
    case5RangeCheck case5ActualBlockKeysOK 140 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock140.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock140KeysPart0


theorem case5SourceBlock141Enum :
    case5RangeCheck case5RowBlockCheck 141 1 = true :=
  case5BoundedRows_check 141 (by decide +kernel)

theorem case5SourceBlock141RowsPart0 : case5RowsForBlock141Part0.all case5RowOk = true := by simp [case5RowsForBlock141Part0]
theorem case5SourceBlock141KeysPart0 :
    case5RowsForBlock141Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock141Part0]

theorem case5SourceBlock141Rows :
    case5RangeCheck case5ActualBlockRowsOK 141 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock141.all case5RowOk) = true
  exact case5SourceBlock141RowsPart0

theorem case5SourceBlock141Keys :
    case5RangeCheck case5ActualBlockKeysOK 141 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock141.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock141KeysPart0


theorem case5SourceBlock142Enum :
    case5RangeCheck case5RowBlockCheck 142 1 = true :=
  case5BoundedRows_check 142 (by decide +kernel)

theorem case5SourceBlock142RowsPart0 : case5RowsForBlock142Part0.all case5RowOk = true := by simp [case5RowsForBlock142Part0]
theorem case5SourceBlock142KeysPart0 :
    case5RowsForBlock142Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock142Part0]

theorem case5SourceBlock142Rows :
    case5RangeCheck case5ActualBlockRowsOK 142 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock142.all case5RowOk) = true
  exact case5SourceBlock142RowsPart0

theorem case5SourceBlock142Keys :
    case5RangeCheck case5ActualBlockKeysOK 142 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock142.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock142KeysPart0


theorem case5SourceBlock143Enum :
    case5RangeCheck case5RowBlockCheck 143 1 = true :=
  case5BoundedRows_check 143 (by decide +kernel)

theorem case5SourceBlock143RowsPart0 : case5RowsForBlock143Part0.all case5RowOk = true := by simp [case5RowsForBlock143Part0]
theorem case5SourceBlock143KeysPart0 :
    case5RowsForBlock143Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock143Part0]

theorem case5SourceBlock143Rows :
    case5RangeCheck case5ActualBlockRowsOK 143 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock143.all case5RowOk) = true
  exact case5SourceBlock143RowsPart0

theorem case5SourceBlock143Keys :
    case5RangeCheck case5ActualBlockKeysOK 143 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock143.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock143KeysPart0


theorem case5SourceBlock144Enum :
    case5RangeCheck case5RowBlockCheck 144 1 = true :=
  case5BoundedRows_check 144 (by decide +kernel)

theorem case5SourceBlock144RowsPart0 : case5RowsForBlock144Part0.all case5RowOk = true := by simp [case5RowsForBlock144Part0]
theorem case5SourceBlock144KeysPart0 :
    case5RowsForBlock144Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock144Part0]

theorem case5SourceBlock144Rows :
    case5RangeCheck case5ActualBlockRowsOK 144 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock144.all case5RowOk) = true
  exact case5SourceBlock144RowsPart0

theorem case5SourceBlock144Keys :
    case5RangeCheck case5ActualBlockKeysOK 144 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock144.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock144KeysPart0


theorem case5SourceBlock145Enum :
    case5RangeCheck case5RowBlockCheck 145 1 = true :=
  case5BoundedRows_check 145 (by decide +kernel)

private theorem case5SourceBlock145RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 145) case5BEntry264.2) = true := by decide +kernel

theorem case5SourceBlock145RowsPart0Item0 : case5RowOk ((145,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((145,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero case5SourceBlock145RowsPart0Item0_batch)
theorem case5SourceBlock145KeysPart0Item0 : decide (((145,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((145,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock145RowsPart0 : case5RowsForBlock145Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock145Part0, List.all_cons, List.all_nil, case5SourceBlock145RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock145KeysPart0 :
    case5RowsForBlock145Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((145,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock145KeysPart0Item0 rfl)

theorem case5SourceBlock145Rows :
    case5RangeCheck case5ActualBlockRowsOK 145 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock145.all case5RowOk) = true
  exact case5SourceBlock145RowsPart0

theorem case5SourceBlock145Keys :
    case5RangeCheck case5ActualBlockKeysOK 145 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock145.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock145KeysPart0


theorem case5SourceBlock146Enum :
    case5RangeCheck case5RowBlockCheck 146 1 = true :=
  case5BoundedRows_check 146 (by decide +kernel)

private theorem case5SourceBlock146RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 146) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 146) case5BEntry265.2)) = true := by decide +kernel

theorem case5SourceBlock146RowsPart0Item0 : case5RowOk ((146,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((146,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock146RowsPart0Item0_batch).1)
theorem case5SourceBlock146KeysPart0Item0 : decide (((146,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((146,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock146RowsPart0Item1 : case5RowOk ((146,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((146,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock146RowsPart0Item0_batch).2)
theorem case5SourceBlock146KeysPart0Item1 : decide (((146,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((146,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock146RowsPart0 : case5RowsForBlock146Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock146Part0, List.all_cons, List.all_nil, case5SourceBlock146RowsPart0Item0, case5SourceBlock146RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock146KeysPart0 :
    case5RowsForBlock146Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((146,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((146,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock146KeysPart0Item0 (case5BoolAndTrue case5SourceBlock146KeysPart0Item1 rfl))

theorem case5SourceBlock146Rows :
    case5RangeCheck case5ActualBlockRowsOK 146 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock146.all case5RowOk) = true
  exact case5SourceBlock146RowsPart0

theorem case5SourceBlock146Keys :
    case5RangeCheck case5ActualBlockKeysOK 146 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock146.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock146KeysPart0


theorem case5SourceBlock147Enum :
    case5RangeCheck case5RowBlockCheck 147 1 = true :=
  case5BoundedRows_check 147 (by decide +kernel)

private theorem case5SourceBlock147RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 147) case5BEntry176.2) = true := by decide +kernel

theorem case5SourceBlock147RowsPart0Item0 : case5RowOk ((147,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((147,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero case5SourceBlock147RowsPart0Item0_batch)
theorem case5SourceBlock147KeysPart0Item0 : decide (((147,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((147,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock147RowsPart0 : case5RowsForBlock147Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock147Part0, List.all_cons, List.all_nil, case5SourceBlock147RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock147KeysPart0 :
    case5RowsForBlock147Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((147,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock147KeysPart0Item0 rfl)

theorem case5SourceBlock147Rows :
    case5RangeCheck case5ActualBlockRowsOK 147 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock147.all case5RowOk) = true
  exact case5SourceBlock147RowsPart0

theorem case5SourceBlock147Keys :
    case5RangeCheck case5ActualBlockKeysOK 147 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock147.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock147KeysPart0


theorem case5SourceBlock148Enum :
    case5RangeCheck case5RowBlockCheck 148 1 = true :=
  case5BoundedRows_check 148 (by decide +kernel)

theorem case5SourceBlock148RowsPart0 : case5RowsForBlock148Part0.all case5RowOk = true := by simp [case5RowsForBlock148Part0]
theorem case5SourceBlock148KeysPart0 :
    case5RowsForBlock148Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock148Part0]

theorem case5SourceBlock148Rows :
    case5RangeCheck case5ActualBlockRowsOK 148 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock148.all case5RowOk) = true
  exact case5SourceBlock148RowsPart0

theorem case5SourceBlock148Keys :
    case5RangeCheck case5ActualBlockKeysOK 148 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock148.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock148KeysPart0


theorem case5SourceBlock149Enum :
    case5RangeCheck case5RowBlockCheck 149 1 = true :=
  case5BoundedRows_check 149 (by decide +kernel)

theorem case5SourceBlock149RowsPart0 : case5RowsForBlock149Part0.all case5RowOk = true := by simp [case5RowsForBlock149Part0]
theorem case5SourceBlock149KeysPart0 :
    case5RowsForBlock149Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock149Part0]

theorem case5SourceBlock149Rows :
    case5RangeCheck case5ActualBlockRowsOK 149 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock149.all case5RowOk) = true
  exact case5SourceBlock149RowsPart0

theorem case5SourceBlock149Keys :
    case5RangeCheck case5ActualBlockKeysOK 149 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock149.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock149KeysPart0


theorem case5SourceBlock150Enum :
    case5RangeCheck case5RowBlockCheck 150 1 = true :=
  case5BoundedRows_check 150 (by decide +kernel)

theorem case5SourceBlock150RowsPart0 : case5RowsForBlock150Part0.all case5RowOk = true := by simp [case5RowsForBlock150Part0]
theorem case5SourceBlock150KeysPart0 :
    case5RowsForBlock150Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock150Part0]

theorem case5SourceBlock150Rows :
    case5RangeCheck case5ActualBlockRowsOK 150 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock150.all case5RowOk) = true
  exact case5SourceBlock150RowsPart0

theorem case5SourceBlock150Keys :
    case5RangeCheck case5ActualBlockKeysOK 150 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock150.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock150KeysPart0


theorem case5SourceBlock151Enum :
    case5RangeCheck case5RowBlockCheck 151 1 = true :=
  case5BoundedRows_check 151 (by decide +kernel)

theorem case5SourceBlock151RowsPart0 : case5RowsForBlock151Part0.all case5RowOk = true := by simp [case5RowsForBlock151Part0]
theorem case5SourceBlock151KeysPart0 :
    case5RowsForBlock151Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock151Part0]

theorem case5SourceBlock151Rows :
    case5RangeCheck case5ActualBlockRowsOK 151 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock151.all case5RowOk) = true
  exact case5SourceBlock151RowsPart0

theorem case5SourceBlock151Keys :
    case5RangeCheck case5ActualBlockKeysOK 151 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock151.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock151KeysPart0


theorem case5SourceBlock152Enum :
    case5RangeCheck case5RowBlockCheck 152 1 = true :=
  case5BoundedRows_check 152 (by decide +kernel)

theorem case5SourceBlock152RowsPart0 : case5RowsForBlock152Part0.all case5RowOk = true := by simp [case5RowsForBlock152Part0]
theorem case5SourceBlock152KeysPart0 :
    case5RowsForBlock152Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock152Part0]

theorem case5SourceBlock152Rows :
    case5RangeCheck case5ActualBlockRowsOK 152 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock152.all case5RowOk) = true
  exact case5SourceBlock152RowsPart0

theorem case5SourceBlock152Keys :
    case5RangeCheck case5ActualBlockKeysOK 152 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock152.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock152KeysPart0


theorem case5SourceBlock153Enum :
    case5RangeCheck case5RowBlockCheck 153 1 = true :=
  case5BoundedRows_check 153 (by decide +kernel)

private theorem case5SourceBlock153RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 153) case5BEntry264.2) = true := by decide +kernel

theorem case5SourceBlock153RowsPart0Item0 : case5RowOk ((153,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((153,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero case5SourceBlock153RowsPart0Item0_batch)
theorem case5SourceBlock153KeysPart0Item0 : decide (((153,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((153,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock153RowsPart0 : case5RowsForBlock153Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock153Part0, List.all_cons, List.all_nil, case5SourceBlock153RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock153KeysPart0 :
    case5RowsForBlock153Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((153,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock153KeysPart0Item0 rfl)

theorem case5SourceBlock153Rows :
    case5RangeCheck case5ActualBlockRowsOK 153 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock153.all case5RowOk) = true
  exact case5SourceBlock153RowsPart0

theorem case5SourceBlock153Keys :
    case5RangeCheck case5ActualBlockKeysOK 153 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock153.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock153KeysPart0

end Conjectures.Erdos.P931.FourThree
