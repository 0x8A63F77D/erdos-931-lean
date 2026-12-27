module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock64Enum :
    case7RangeCheck case7RowBlockCheck 64 1 = true :=
  case7BoundedRows_check 64 (by decide +kernel)

private theorem case7SourceBlock64RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 64) case7BEntry65.2) = true := by decide +kernel

theorem case7SourceBlock64RowsPart0Item0 : case7RowOk ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero case7SourceBlock64RowsPart0Item0_batch)
theorem case7SourceBlock64KeysPart0Item0 : decide (((64,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock64RowsPart0 : case7RowsForBlock64Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock64Part0, List.all_cons, List.all_nil, case7SourceBlock64RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock64KeysPart0 :
    case7RowsForBlock64Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock64KeysPart0Item0 rfl)

theorem case7SourceBlock64Rows :
    case7RangeCheck case7ActualBlockRowsOK 64 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock64.all case7RowOk) = true
  exact case7SourceBlock64RowsPart0

theorem case7SourceBlock64Keys :
    case7RangeCheck case7ActualBlockKeysOK 64 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock64.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock64KeysPart0


theorem case7SourceBlock65Enum :
    case7RangeCheck case7RowBlockCheck 65 1 = true :=
  case7BoundedRows_check 65 (by decide +kernel)

private theorem case7SourceBlock65RowsPart0Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 65) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 65) case7BEntry66.2)) = true := by decide +kernel

theorem case7SourceBlock65RowsPart0Item0 : case7RowOk ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock65RowsPart0Item0_batch).1)
theorem case7SourceBlock65KeysPart0Item0 : decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock65RowsPart0Item1 : case7RowOk ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock65RowsPart0Item0_batch).2)
theorem case7SourceBlock65KeysPart0Item1 : decide (((65,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock65RowsPart0 : case7RowsForBlock65Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock65Part0, List.all_cons, List.all_nil, case7SourceBlock65RowsPart0Item0, case7SourceBlock65RowsPart0Item1, Bool.true_and]

theorem case7SourceBlock65KeysPart0 :
    case7RowsForBlock65Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((65,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock65KeysPart0Item0 (case7BoolAndTrue case7SourceBlock65KeysPart0Item1 rfl))

theorem case7SourceBlock65Rows :
    case7RangeCheck case7ActualBlockRowsOK 65 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock65.all case7RowOk) = true
  exact case7SourceBlock65RowsPart0

theorem case7SourceBlock65Keys :
    case7RangeCheck case7ActualBlockKeysOK 65 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock65.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock65KeysPart0


theorem case7SourceBlock66Enum :
    case7RangeCheck case7RowBlockCheck 66 1 = true :=
  case7BoundedRows_check 66 (by decide +kernel)

theorem case7SourceBlock66RowsPart0 : case7RowsForBlock66Part0.all case7RowOk = true := by simp [case7RowsForBlock66Part0]
theorem case7SourceBlock66KeysPart0 :
    case7RowsForBlock66Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock66Part0]

theorem case7SourceBlock66Rows :
    case7RangeCheck case7ActualBlockRowsOK 66 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock66.all case7RowOk) = true
  exact case7SourceBlock66RowsPart0

theorem case7SourceBlock66Keys :
    case7RangeCheck case7ActualBlockKeysOK 66 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock66.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock66KeysPart0


theorem case7SourceBlock67Enum :
    case7RangeCheck case7RowBlockCheck 67 1 = true :=
  case7BoundedRows_check 67 (by decide +kernel)

theorem case7SourceBlock67RowsPart0 : case7RowsForBlock67Part0.all case7RowOk = true := by simp [case7RowsForBlock67Part0]
theorem case7SourceBlock67KeysPart0 :
    case7RowsForBlock67Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock67Part0]

theorem case7SourceBlock67Rows :
    case7RangeCheck case7ActualBlockRowsOK 67 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock67.all case7RowOk) = true
  exact case7SourceBlock67RowsPart0

theorem case7SourceBlock67Keys :
    case7RangeCheck case7ActualBlockKeysOK 67 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock67.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock67KeysPart0


theorem case7SourceBlock68Enum :
    case7RangeCheck case7RowBlockCheck 68 1 = true :=
  case7BoundedRows_check 68 (by decide +kernel)

theorem case7SourceBlock68RowsPart0 : case7RowsForBlock68Part0.all case7RowOk = true := by simp [case7RowsForBlock68Part0]
theorem case7SourceBlock68KeysPart0 :
    case7RowsForBlock68Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock68Part0]

theorem case7SourceBlock68Rows :
    case7RangeCheck case7ActualBlockRowsOK 68 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock68.all case7RowOk) = true
  exact case7SourceBlock68RowsPart0

theorem case7SourceBlock68Keys :
    case7RangeCheck case7ActualBlockKeysOK 68 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock68.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock68KeysPart0


theorem case7SourceBlock69Enum :
    case7RangeCheck case7RowBlockCheck 69 1 = true :=
  case7BoundedRows_check 69 (by decide +kernel)

theorem case7SourceBlock69RowsPart0 : case7RowsForBlock69Part0.all case7RowOk = true := by simp [case7RowsForBlock69Part0]
theorem case7SourceBlock69KeysPart0 :
    case7RowsForBlock69Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock69Part0]

theorem case7SourceBlock69Rows :
    case7RangeCheck case7ActualBlockRowsOK 69 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock69.all case7RowOk) = true
  exact case7SourceBlock69RowsPart0

theorem case7SourceBlock69Keys :
    case7RangeCheck case7ActualBlockKeysOK 69 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock69.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock69KeysPart0


theorem case7SourceBlock70Enum :
    case7RangeCheck case7RowBlockCheck 70 1 = true :=
  case7BoundedRows_check 70 (by decide +kernel)

theorem case7SourceBlock70RowsPart0 : case7RowsForBlock70Part0.all case7RowOk = true := by simp [case7RowsForBlock70Part0]
theorem case7SourceBlock70KeysPart0 :
    case7RowsForBlock70Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  simp [case7RowsForBlock70Part0]

theorem case7SourceBlock70Rows :
    case7RangeCheck case7ActualBlockRowsOK 70 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock70.all case7RowOk) = true
  exact case7SourceBlock70RowsPart0

theorem case7SourceBlock70Keys :
    case7RangeCheck case7ActualBlockKeysOK 70 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock70.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock70KeysPart0


theorem case7SourceBlock71Enum :
    case7RangeCheck case7RowBlockCheck 71 1 = true :=
  case7BoundedRows_check 71 (by decide +kernel)

private theorem case7SourceBlock71RowsPart0Item0_batch :
    (sparseRow (case7LookupBlock case7BlockCache 71) case7BEntry65.2) = true := by decide +kernel

theorem case7SourceBlock71RowsPart0Item0 : case7RowOk ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero case7SourceBlock71RowsPart0Item0_batch)
theorem case7SourceBlock71KeysPart0Item0 : decide (((71,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock71RowsPart0 : case7RowsForBlock71Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock71Part0, List.all_cons, List.all_nil, case7SourceBlock71RowsPart0Item0, Bool.true_and]

theorem case7SourceBlock71KeysPart0 :
    case7RowsForBlock71Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((71,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock71KeysPart0Item0 rfl)

theorem case7SourceBlock71Rows :
    case7RangeCheck case7ActualBlockRowsOK 71 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock71.all case7RowOk) = true
  exact case7SourceBlock71RowsPart0

theorem case7SourceBlock71Keys :
    case7RangeCheck case7ActualBlockKeysOK 71 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock71.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  exact case7SourceBlock71KeysPart0


theorem case7SourceBlock72Enum :
    case7RangeCheck case7RowBlockCheck 72 1 = true :=
  case7BoundedRows_check 72 (by decide +kernel)

private theorem case7SourceBlock72RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry160.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry161.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry162.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry163.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry164.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry165.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry166.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry167.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart0Item0 : case7RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart0Item0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry160 case7BEntryMem160 (by decide))

theorem case7SourceBlock72RowsPart0Item1 : case7RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart0Item1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry161 case7BEntryMem161 (by decide))

theorem case7SourceBlock72RowsPart0Item2 : case7RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart0Item2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry162 case7BEntryMem162 (by decide))

theorem case7SourceBlock72RowsPart0Item3 : case7RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart0Item3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry163 case7BEntryMem163 (by decide))

theorem case7SourceBlock72RowsPart0 : case7RowsForBlock72Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part0, List.all_cons, List.all_nil, case7SourceBlock72RowsPart0Item0, case7SourceBlock72RowsPart0Item1, case7SourceBlock72RowsPart0Item2, case7SourceBlock72RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart0 :
    case7RowsForBlock72Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart0Item0 (case7BoolAndTrue case7SourceBlock72KeysPart0Item1 (case7BoolAndTrue case7SourceBlock72KeysPart0Item2 (case7BoolAndTrue case7SourceBlock72KeysPart0Item3 rfl))))

theorem case7SourceBlock72RowsPart1Item0 : case7RowOk ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart1Item0 : decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry164 case7BEntryMem164 (by decide))

theorem case7SourceBlock72RowsPart1Item1 : case7RowOk ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart1Item1 : decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry165 case7BEntryMem165 (by decide))

theorem case7SourceBlock72RowsPart1Item2 : case7RowOk ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart1Item2 : decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry166 case7BEntryMem166 (by decide))

theorem case7SourceBlock72RowsPart1Item3 : case7RowOk ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart1Item3 : decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry167 case7BEntryMem167 (by decide))

theorem case7SourceBlock72RowsPart1 : case7RowsForBlock72Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part1, List.all_cons, List.all_nil, case7SourceBlock72RowsPart1Item0, case7SourceBlock72RowsPart1Item1, case7SourceBlock72RowsPart1Item2, case7SourceBlock72RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart1 :
    case7RowsForBlock72Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart1Item0 (case7BoolAndTrue case7SourceBlock72KeysPart1Item1 (case7BoolAndTrue case7SourceBlock72KeysPart1Item2 (case7BoolAndTrue case7SourceBlock72KeysPart1Item3 rfl))))

private theorem case7SourceBlock72RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry168.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry169.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry170.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry171.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry172.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry173.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry174.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry175.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart2Item0 : case7RowOk ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart2Item0 : decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry168 case7BEntryMem168 (by decide))

theorem case7SourceBlock72RowsPart2Item1 : case7RowOk ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry169 case7BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart2Item1 : decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry169 case7BEntryMem169 (by decide))

theorem case7SourceBlock72RowsPart2Item2 : case7RowOk ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry170 case7BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart2Item2 : decide (((72,⟨3,0,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry170 case7BEntryMem170 (by decide))

theorem case7SourceBlock72RowsPart2Item3 : case7RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart2Item3 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry171 case7BEntryMem171 (by decide))

theorem case7SourceBlock72RowsPart2 : case7RowsForBlock72Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part2, List.all_cons, List.all_nil, case7SourceBlock72RowsPart2Item0, case7SourceBlock72RowsPart2Item1, case7SourceBlock72RowsPart2Item2, case7SourceBlock72RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart2 :
    case7RowsForBlock72Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart2Item0 (case7BoolAndTrue case7SourceBlock72KeysPart2Item1 (case7BoolAndTrue case7SourceBlock72KeysPart2Item2 (case7BoolAndTrue case7SourceBlock72KeysPart2Item3 rfl))))

theorem case7SourceBlock72RowsPart3Item0 : case7RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart3Item0 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry172 case7BEntryMem172 (by decide))

theorem case7SourceBlock72RowsPart3Item1 : case7RowOk ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart3Item1 : decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry173 case7BEntryMem173 (by decide))

theorem case7SourceBlock72RowsPart3Item2 : case7RowOk ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart3Item2 : decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry174 case7BEntryMem174 (by decide))

theorem case7SourceBlock72RowsPart3Item3 : case7RowOk ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart3Item3 : decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry175 case7BEntryMem175 (by decide))

theorem case7SourceBlock72RowsPart3 : case7RowsForBlock72Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part3, List.all_cons, List.all_nil, case7SourceBlock72RowsPart3Item0, case7SourceBlock72RowsPart3Item1, case7SourceBlock72RowsPart3Item2, case7SourceBlock72RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart3 :
    case7RowsForBlock72Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart3Item0 (case7BoolAndTrue case7SourceBlock72KeysPart3Item1 (case7BoolAndTrue case7SourceBlock72KeysPart3Item2 (case7BoolAndTrue case7SourceBlock72KeysPart3Item3 rfl))))

private theorem case7SourceBlock72RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry176.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry177.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry178.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry179.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry180.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry181.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry182.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry183.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart4Item0 : case7RowOk ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart4Item0 : decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry176 case7BEntryMem176 (by decide))

theorem case7SourceBlock72RowsPart4Item1 : case7RowOk ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart4Item1 : decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry177 case7BEntryMem177 (by decide))

theorem case7SourceBlock72RowsPart4Item2 : case7RowOk ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry178 case7BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart4Item2 : decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry178 case7BEntryMem178 (by decide))

theorem case7SourceBlock72RowsPart4Item3 : case7RowOk ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry179 case7BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart4Item3 : decide (((72,⟨3,0,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry179 case7BEntryMem179 (by decide))

theorem case7SourceBlock72RowsPart4 : case7RowsForBlock72Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part4, List.all_cons, List.all_nil, case7SourceBlock72RowsPart4Item0, case7SourceBlock72RowsPart4Item1, case7SourceBlock72RowsPart4Item2, case7SourceBlock72RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart4 :
    case7RowsForBlock72Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart4Item0 (case7BoolAndTrue case7SourceBlock72KeysPart4Item1 (case7BoolAndTrue case7SourceBlock72KeysPart4Item2 (case7BoolAndTrue case7SourceBlock72KeysPart4Item3 rfl))))

theorem case7SourceBlock72RowsPart5Item0 : case7RowOk ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart5Item0 : decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry180 case7BEntryMem180 (by decide))

theorem case7SourceBlock72RowsPart5Item1 : case7RowOk ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart5Item1 : decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry181 case7BEntryMem181 (by decide))

theorem case7SourceBlock72RowsPart5Item2 : case7RowOk ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart5Item2 : decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry182 case7BEntryMem182 (by decide))

theorem case7SourceBlock72RowsPart5Item3 : case7RowOk ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart5Item3 : decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry183 case7BEntryMem183 (by decide))

theorem case7SourceBlock72RowsPart5 : case7RowsForBlock72Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part5, List.all_cons, List.all_nil, case7SourceBlock72RowsPart5Item0, case7SourceBlock72RowsPart5Item1, case7SourceBlock72RowsPart5Item2, case7SourceBlock72RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart5 :
    case7RowsForBlock72Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart5Item0 (case7BoolAndTrue case7SourceBlock72KeysPart5Item1 (case7BoolAndTrue case7SourceBlock72KeysPart5Item2 (case7BoolAndTrue case7SourceBlock72KeysPart5Item3 rfl))))

private theorem case7SourceBlock72RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry184.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry185.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry186.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry187.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry188.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry189.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry190.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry191.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart6Item0 : case7RowOk ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart6Item0 : decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry184 case7BEntryMem184 (by decide))

theorem case7SourceBlock72RowsPart6Item1 : case7RowOk ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry185 case7BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart6Item1 : decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry185 case7BEntryMem185 (by decide))

theorem case7SourceBlock72RowsPart6Item2 : case7RowOk ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry186 case7BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart6Item2 : decide (((72,⟨3,0,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry186 case7BEntryMem186 (by decide))

theorem case7SourceBlock72RowsPart6Item3 : case7RowOk ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart6Item3 : decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry187 case7BEntryMem187 (by decide))

theorem case7SourceBlock72RowsPart6 : case7RowsForBlock72Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part6, List.all_cons, List.all_nil, case7SourceBlock72RowsPart6Item0, case7SourceBlock72RowsPart6Item1, case7SourceBlock72RowsPart6Item2, case7SourceBlock72RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart6 :
    case7RowsForBlock72Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart6Item0 (case7BoolAndTrue case7SourceBlock72KeysPart6Item1 (case7BoolAndTrue case7SourceBlock72KeysPart6Item2 (case7BoolAndTrue case7SourceBlock72KeysPart6Item3 rfl))))

theorem case7SourceBlock72RowsPart7Item0 : case7RowOk ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart7Item0 : decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry188 case7BEntryMem188 (by decide))

theorem case7SourceBlock72RowsPart7Item1 : case7RowOk ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart7Item1 : decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry189 case7BEntryMem189 (by decide))

theorem case7SourceBlock72RowsPart7Item2 : case7RowOk ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry190 case7BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart7Item2 : decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry190 case7BEntryMem190 (by decide))

theorem case7SourceBlock72RowsPart7Item3 : case7RowOk ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry191 case7BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart7Item3 : decide (((72,⟨3,0,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry191 case7BEntryMem191 (by decide))

theorem case7SourceBlock72RowsPart7 : case7RowsForBlock72Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part7, List.all_cons, List.all_nil, case7SourceBlock72RowsPart7Item0, case7SourceBlock72RowsPart7Item1, case7SourceBlock72RowsPart7Item2, case7SourceBlock72RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart7 :
    case7RowsForBlock72Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart7Item0 (case7BoolAndTrue case7SourceBlock72KeysPart7Item1 (case7BoolAndTrue case7SourceBlock72KeysPart7Item2 (case7BoolAndTrue case7SourceBlock72KeysPart7Item3 rfl))))

private theorem case7SourceBlock72RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry192.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry193.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry194.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry195.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry196.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry197.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry198.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry199.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart8Item0 : case7RowOk ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart8Item0 : decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry192 case7BEntryMem192 (by decide))

theorem case7SourceBlock72RowsPart8Item1 : case7RowOk ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry193 case7BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart8Item1 : decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry193 case7BEntryMem193 (by decide))

theorem case7SourceBlock72RowsPart8Item2 : case7RowOk ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry194 case7BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart8Item2 : decide (((72,⟨3,0,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry194 case7BEntryMem194 (by decide))

theorem case7SourceBlock72RowsPart8Item3 : case7RowOk ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry195 case7BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart8Item3 : decide (((72,⟨3,0,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry195 case7BEntryMem195 (by decide))

theorem case7SourceBlock72RowsPart8 : case7RowsForBlock72Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part8, List.all_cons, List.all_nil, case7SourceBlock72RowsPart8Item0, case7SourceBlock72RowsPart8Item1, case7SourceBlock72RowsPart8Item2, case7SourceBlock72RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart8 :
    case7RowsForBlock72Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart8Item0 (case7BoolAndTrue case7SourceBlock72KeysPart8Item1 (case7BoolAndTrue case7SourceBlock72KeysPart8Item2 (case7BoolAndTrue case7SourceBlock72KeysPart8Item3 rfl))))

theorem case7SourceBlock72RowsPart9Item0 : case7RowOk ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart9Item0 : decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry196 case7BEntryMem196 (by decide))

theorem case7SourceBlock72RowsPart9Item1 : case7RowOk ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart9Item1 : decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry197 case7BEntryMem197 (by decide))

theorem case7SourceBlock72RowsPart9Item2 : case7RowOk ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart9Item2 : decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry198 case7BEntryMem198 (by decide))

theorem case7SourceBlock72RowsPart9Item3 : case7RowOk ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart9Item3 : decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry199 case7BEntryMem199 (by decide))

theorem case7SourceBlock72RowsPart9 : case7RowsForBlock72Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part9, List.all_cons, List.all_nil, case7SourceBlock72RowsPart9Item0, case7SourceBlock72RowsPart9Item1, case7SourceBlock72RowsPart9Item2, case7SourceBlock72RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart9 :
    case7RowsForBlock72Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart9Item0 (case7BoolAndTrue case7SourceBlock72KeysPart9Item1 (case7BoolAndTrue case7SourceBlock72KeysPart9Item2 (case7BoolAndTrue case7SourceBlock72KeysPart9Item3 rfl))))

private theorem case7SourceBlock72RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry200.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry201.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry202.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry203.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry204.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry205.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry206.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry207.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart10Item0 : case7RowOk ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart10Item0 : decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry200 case7BEntryMem200 (by decide))

theorem case7SourceBlock72RowsPart10Item1 : case7RowOk ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry201 case7BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart10Item1 : decide (((72,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry201 case7BEntryMem201 (by decide))

theorem case7SourceBlock72RowsPart10Item2 : case7RowOk ((72,⟨3,0,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry202 case7BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart10Item2 : decide (((72,⟨3,0,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry202 case7BEntryMem202 (by decide))

theorem case7SourceBlock72RowsPart10Item3 : case7RowOk ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart10Item3 : decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry203 case7BEntryMem203 (by decide))

theorem case7SourceBlock72RowsPart10 : case7RowsForBlock72Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part10, List.all_cons, List.all_nil, case7SourceBlock72RowsPart10Item0, case7SourceBlock72RowsPart10Item1, case7SourceBlock72RowsPart10Item2, case7SourceBlock72RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart10 :
    case7RowsForBlock72Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart10Item0 (case7BoolAndTrue case7SourceBlock72KeysPart10Item1 (case7BoolAndTrue case7SourceBlock72KeysPart10Item2 (case7BoolAndTrue case7SourceBlock72KeysPart10Item3 rfl))))

theorem case7SourceBlock72RowsPart11Item0 : case7RowOk ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart11Item0 : decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry204 case7BEntryMem204 (by decide))

theorem case7SourceBlock72RowsPart11Item1 : case7RowOk ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart11Item1 : decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry205 case7BEntryMem205 (by decide))

theorem case7SourceBlock72RowsPart11Item2 : case7RowOk ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry206 case7BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart11Item2 : decide (((72,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry206 case7BEntryMem206 (by decide))

theorem case7SourceBlock72RowsPart11Item3 : case7RowOk ((72,⟨3,0,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry207 case7BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart11Item3 : decide (((72,⟨3,0,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry207 case7BEntryMem207 (by decide))

theorem case7SourceBlock72RowsPart11 : case7RowsForBlock72Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part11, List.all_cons, List.all_nil, case7SourceBlock72RowsPart11Item0, case7SourceBlock72RowsPart11Item1, case7SourceBlock72RowsPart11Item2, case7SourceBlock72RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart11 :
    case7RowsForBlock72Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart11Item0 (case7BoolAndTrue case7SourceBlock72KeysPart11Item1 (case7BoolAndTrue case7SourceBlock72KeysPart11Item2 (case7BoolAndTrue case7SourceBlock72KeysPart11Item3 rfl))))

private theorem case7SourceBlock72RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry208.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry209.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry210.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry211.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry212.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry213.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry214.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry215.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart12Item0 : case7RowOk ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart12Item0 : decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry208 case7BEntryMem208 (by decide))

theorem case7SourceBlock72RowsPart12Item1 : case7RowOk ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry209 case7BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart12Item1 : decide (((72,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry209 case7BEntryMem209 (by decide))

theorem case7SourceBlock72RowsPart12Item2 : case7RowOk ((72,⟨3,0,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry210 case7BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart12Item2 : decide (((72,⟨3,0,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry210 case7BEntryMem210 (by decide))

theorem case7SourceBlock72RowsPart12Item3 : case7RowOk ((72,⟨3,0,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry211 case7BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart12Item3 : decide (((72,⟨3,0,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry211 case7BEntryMem211 (by decide))

theorem case7SourceBlock72RowsPart12 : case7RowsForBlock72Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part12, List.all_cons, List.all_nil, case7SourceBlock72RowsPart12Item0, case7SourceBlock72RowsPart12Item1, case7SourceBlock72RowsPart12Item2, case7SourceBlock72RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart12 :
    case7RowsForBlock72Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart12Item0 (case7BoolAndTrue case7SourceBlock72KeysPart12Item1 (case7BoolAndTrue case7SourceBlock72KeysPart12Item2 (case7BoolAndTrue case7SourceBlock72KeysPart12Item3 rfl))))

theorem case7SourceBlock72RowsPart13Item0 : case7RowOk ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart13Item0 : decide (((72,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry212 case7BEntryMem212 (by decide))

theorem case7SourceBlock72RowsPart13Item1 : case7RowOk ((72,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry213 case7BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart13Item1 : decide (((72,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry213 case7BEntryMem213 (by decide))

theorem case7SourceBlock72RowsPart13Item2 : case7RowOk ((72,⟨3,0,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry214 case7BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart13Item2 : decide (((72,⟨3,0,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry214 case7BEntryMem214 (by decide))

theorem case7SourceBlock72RowsPart13Item3 : case7RowOk ((72,⟨3,0,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry215 case7BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart13Item3 : decide (((72,⟨3,0,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry215 case7BEntryMem215 (by decide))

theorem case7SourceBlock72RowsPart13 : case7RowsForBlock72Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part13, List.all_cons, List.all_nil, case7SourceBlock72RowsPart13Item0, case7SourceBlock72RowsPart13Item1, case7SourceBlock72RowsPart13Item2, case7SourceBlock72RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart13 :
    case7RowsForBlock72Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart13Item0 (case7BoolAndTrue case7SourceBlock72KeysPart13Item1 (case7BoolAndTrue case7SourceBlock72KeysPart13Item2 (case7BoolAndTrue case7SourceBlock72KeysPart13Item3 rfl))))

private theorem case7SourceBlock72RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry216.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry217.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry218.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry219.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry220.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry221.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry222.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry223.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart14Item0 : case7RowOk ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart14Item0 : decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry216 case7BEntryMem216 (by decide))

theorem case7SourceBlock72RowsPart14Item1 : case7RowOk ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart14Item1 : decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry217 case7BEntryMem217 (by decide))

theorem case7SourceBlock72RowsPart14Item2 : case7RowOk ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart14Item2 : decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry218 case7BEntryMem218 (by decide))

theorem case7SourceBlock72RowsPart14Item3 : case7RowOk ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry219 case7BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart14Item3 : decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry219 case7BEntryMem219 (by decide))

theorem case7SourceBlock72RowsPart14 : case7RowsForBlock72Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part14, List.all_cons, List.all_nil, case7SourceBlock72RowsPart14Item0, case7SourceBlock72RowsPart14Item1, case7SourceBlock72RowsPart14Item2, case7SourceBlock72RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart14 :
    case7RowsForBlock72Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart14Item0 (case7BoolAndTrue case7SourceBlock72KeysPart14Item1 (case7BoolAndTrue case7SourceBlock72KeysPart14Item2 (case7BoolAndTrue case7SourceBlock72KeysPart14Item3 rfl))))

theorem case7SourceBlock72RowsPart15Item0 : case7RowOk ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry220 case7BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart15Item0 : decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry220 case7BEntryMem220 (by decide))

theorem case7SourceBlock72RowsPart15Item1 : case7RowOk ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart15Item1 : decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry221 case7BEntryMem221 (by decide))

theorem case7SourceBlock72RowsPart15Item2 : case7RowOk ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry222 case7BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart15Item2 : decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry222 case7BEntryMem222 (by decide))

theorem case7SourceBlock72RowsPart15Item3 : case7RowOk ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry223 case7BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart15Item3 : decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry223 case7BEntryMem223 (by decide))

theorem case7SourceBlock72RowsPart15 : case7RowsForBlock72Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part15, List.all_cons, List.all_nil, case7SourceBlock72RowsPart15Item0, case7SourceBlock72RowsPart15Item1, case7SourceBlock72RowsPart15Item2, case7SourceBlock72RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart15 :
    case7RowsForBlock72Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart15Item0 (case7BoolAndTrue case7SourceBlock72KeysPart15Item1 (case7BoolAndTrue case7SourceBlock72KeysPart15Item2 (case7BoolAndTrue case7SourceBlock72KeysPart15Item3 rfl))))

private theorem case7SourceBlock72RowsPart16Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry224.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry225.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry226.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry227.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry228.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry229.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry230.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry231.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart16Item0 : case7RowOk ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry224 case7BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart16Item0 : decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry224 case7BEntryMem224 (by decide))

theorem case7SourceBlock72RowsPart16Item1 : case7RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart16Item1 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry225 case7BEntryMem225 (by decide))

theorem case7SourceBlock72RowsPart16Item2 : case7RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart16Item2 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry226 case7BEntryMem226 (by decide))

theorem case7SourceBlock72RowsPart16Item3 : case7RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart16Item3 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry227 case7BEntryMem227 (by decide))

theorem case7SourceBlock72RowsPart16 : case7RowsForBlock72Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part16, List.all_cons, List.all_nil, case7SourceBlock72RowsPart16Item0, case7SourceBlock72RowsPart16Item1, case7SourceBlock72RowsPart16Item2, case7SourceBlock72RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart16 :
    case7RowsForBlock72Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart16Item0 (case7BoolAndTrue case7SourceBlock72KeysPart16Item1 (case7BoolAndTrue case7SourceBlock72KeysPart16Item2 (case7BoolAndTrue case7SourceBlock72KeysPart16Item3 rfl))))

theorem case7SourceBlock72RowsPart17Item0 : case7RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart17Item0 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry228 case7BEntryMem228 (by decide))

theorem case7SourceBlock72RowsPart17Item1 : case7RowOk ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart17Item1 : decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry229 case7BEntryMem229 (by decide))

theorem case7SourceBlock72RowsPart17Item2 : case7RowOk ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart17Item2 : decide (((72,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry230 case7BEntryMem230 (by decide))

theorem case7SourceBlock72RowsPart17Item3 : case7RowOk ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart17Item3 : decide (((72,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry231 case7BEntryMem231 (by decide))

theorem case7SourceBlock72RowsPart17 : case7RowsForBlock72Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part17, List.all_cons, List.all_nil, case7SourceBlock72RowsPart17Item0, case7SourceBlock72RowsPart17Item1, case7SourceBlock72RowsPart17Item2, case7SourceBlock72RowsPart17Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart17 :
    case7RowsForBlock72Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart17Item0 (case7BoolAndTrue case7SourceBlock72KeysPart17Item1 (case7BoolAndTrue case7SourceBlock72KeysPart17Item2 (case7BoolAndTrue case7SourceBlock72KeysPart17Item3 rfl))))

private theorem case7SourceBlock72RowsPart18Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry232.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry233.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry234.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry235.2))) && (((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry236.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry237.2)) && ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry238.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry239.2)))) = true := by decide +kernel

theorem case7SourceBlock72RowsPart18Item0 : case7RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).1).1).1)
theorem case7SourceBlock72KeysPart18Item0 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry232 case7BEntryMem232 (by decide))

theorem case7SourceBlock72RowsPart18Item1 : case7RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).1).1).2)
theorem case7SourceBlock72KeysPart18Item1 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry233 case7BEntryMem233 (by decide))

theorem case7SourceBlock72RowsPart18Item2 : case7RowOk ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).1).2).1)
theorem case7SourceBlock72KeysPart18Item2 : decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry234 case7BEntryMem234 (by decide))

theorem case7SourceBlock72RowsPart18Item3 : case7RowOk ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).1).2).2)
theorem case7SourceBlock72KeysPart18Item3 : decide (((72,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry235 case7BEntryMem235 (by decide))

theorem case7SourceBlock72RowsPart18 : case7RowsForBlock72Part18.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part18, List.all_cons, List.all_nil, case7SourceBlock72RowsPart18Item0, case7SourceBlock72RowsPart18Item1, case7SourceBlock72RowsPart18Item2, case7SourceBlock72RowsPart18Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart18 :
    case7RowsForBlock72Part18.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart18Item0 (case7BoolAndTrue case7SourceBlock72KeysPart18Item1 (case7BoolAndTrue case7SourceBlock72KeysPart18Item2 (case7BoolAndTrue case7SourceBlock72KeysPart18Item3 rfl))))

theorem case7SourceBlock72RowsPart19Item0 : case7RowOk ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).2).1).1)
theorem case7SourceBlock72KeysPart19Item0 : decide (((72,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry236 case7BEntryMem236 (by decide))

theorem case7SourceBlock72RowsPart19Item1 : case7RowOk ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).2).1).2)
theorem case7SourceBlock72KeysPart19Item1 : decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry237 case7BEntryMem237 (by decide))

theorem case7SourceBlock72RowsPart19Item2 : case7RowOk ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).2).2).1)
theorem case7SourceBlock72KeysPart19Item2 : decide (((72,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry238 case7BEntryMem238 (by decide))

theorem case7SourceBlock72RowsPart19Item3 : case7RowOk ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock72RowsPart18Item0_batch).2).2).2)
theorem case7SourceBlock72KeysPart19Item3 : decide (((72,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry239 case7BEntryMem239 (by decide))

theorem case7SourceBlock72RowsPart19 : case7RowsForBlock72Part19.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part19, List.all_cons, List.all_nil, case7SourceBlock72RowsPart19Item0, case7SourceBlock72RowsPart19Item1, case7SourceBlock72RowsPart19Item2, case7SourceBlock72RowsPart19Item3, Bool.true_and]

theorem case7SourceBlock72KeysPart19 :
    case7RowsForBlock72Part19.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart19Item0 (case7BoolAndTrue case7SourceBlock72KeysPart19Item1 (case7BoolAndTrue case7SourceBlock72KeysPart19Item2 (case7BoolAndTrue case7SourceBlock72KeysPart19Item3 rfl))))

private theorem case7SourceBlock72RowsPart20Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry240.2) && (sparseRow (case7LookupBlock case7BlockCache 72) case7BEntry241.2)) = true := by decide +kernel

theorem case7SourceBlock72RowsPart20Item0 : case7RowOk ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock72RowsPart20Item0_batch).1)
theorem case7SourceBlock72KeysPart20Item0 : decide (((72,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry240 case7BEntryMem240 (by decide))

theorem case7SourceBlock72RowsPart20Item1 : case7RowOk ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock72RowsPart20Item0_batch).2)
theorem case7SourceBlock72KeysPart20Item1 : decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry241 case7BEntryMem241 (by decide))

theorem case7SourceBlock72RowsPart20 : case7RowsForBlock72Part20.all case7RowOk = true := by
  simp only [case7RowsForBlock72Part20, List.all_cons, List.all_nil, case7SourceBlock72RowsPart20Item0, case7SourceBlock72RowsPart20Item1, Bool.true_and]

theorem case7SourceBlock72KeysPart20 :
    case7RowsForBlock72Part20.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock72KeysPart20Item0 (case7BoolAndTrue case7SourceBlock72KeysPart20Item1 rfl))

theorem case7SourceBlock72Rows :
    case7RangeCheck case7ActualBlockRowsOK 72 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock72.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock72RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock72RowsPart0 p hp

theorem case7SourceBlock72Keys :
    case7RangeCheck case7ActualBlockKeysOK 72 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock72.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock72KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock72KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
