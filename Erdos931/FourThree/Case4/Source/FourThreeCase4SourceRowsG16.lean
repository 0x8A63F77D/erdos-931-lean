module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock63Enum :
    case4RangeCheck case4RowBlockCheck 63 1 = true :=
  case4BoundedRows_check 63 (by decide +kernel)

theorem case4SourceBlock63RowsPart0 : case4RowsForBlock63Part0.all case4RowOk = true := by simp [case4RowsForBlock63Part0]
theorem case4SourceBlock63KeysPart0 :
    case4RowsForBlock63Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock63Part0]

theorem case4SourceBlock63Rows :
    case4RangeCheck case4ActualBlockRowsOK 63 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock63.all case4RowOk) = true
  exact case4SourceBlock63RowsPart0

theorem case4SourceBlock63Keys :
    case4RangeCheck case4ActualBlockKeysOK 63 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock63.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock63KeysPart0


theorem case4SourceBlock64Enum :
    case4RangeCheck case4RowBlockCheck 64 1 = true :=
  case4BoundedRows_check 64 (by decide +kernel)

private theorem case4SourceBlock64RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 64) case4BEntry62.2) = true := by decide +kernel

theorem case4SourceBlock64RowsPart0Item0 : case4RowOk ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero case4SourceBlock64RowsPart0Item0_batch)
theorem case4SourceBlock64KeysPart0Item0 : decide (((64,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((64,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock64RowsPart0 : case4RowsForBlock64Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock64Part0, List.all_cons, List.all_nil, case4SourceBlock64RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock64KeysPart0 :
    case4RowsForBlock64Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((64,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock64KeysPart0Item0 rfl)

theorem case4SourceBlock64Rows :
    case4RangeCheck case4ActualBlockRowsOK 64 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock64.all case4RowOk) = true
  exact case4SourceBlock64RowsPart0

theorem case4SourceBlock64Keys :
    case4RangeCheck case4ActualBlockKeysOK 64 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock64.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock64KeysPart0


theorem case4SourceBlock65Enum :
    case4RangeCheck case4RowBlockCheck 65 1 = true :=
  case4BoundedRows_check 65 (by decide +kernel)

private theorem case4SourceBlock65RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 65) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 65) case4BEntry63.2)) = true := by decide +kernel

theorem case4SourceBlock65RowsPart0Item0 : case4RowOk ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock65RowsPart0Item0_batch).1)
theorem case4SourceBlock65KeysPart0Item0 : decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock65RowsPart0Item1 : case4RowOk ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock65RowsPart0Item0_batch).2)
theorem case4SourceBlock65KeysPart0Item1 : decide (((65,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((65,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock65RowsPart0 : case4RowsForBlock65Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock65Part0, List.all_cons, List.all_nil, case4SourceBlock65RowsPart0Item0, case4SourceBlock65RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock65KeysPart0 :
    case4RowsForBlock65Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((65,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock65KeysPart0Item0 (case4BoolAndTrue case4SourceBlock65KeysPart0Item1 rfl))

theorem case4SourceBlock65Rows :
    case4RangeCheck case4ActualBlockRowsOK 65 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock65.all case4RowOk) = true
  exact case4SourceBlock65RowsPart0

theorem case4SourceBlock65Keys :
    case4RangeCheck case4ActualBlockKeysOK 65 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock65.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock65KeysPart0


theorem case4SourceBlock66Enum :
    case4RangeCheck case4RowBlockCheck 66 1 = true :=
  case4BoundedRows_check 66 (by decide +kernel)

theorem case4SourceBlock66RowsPart0 : case4RowsForBlock66Part0.all case4RowOk = true := by simp [case4RowsForBlock66Part0]
theorem case4SourceBlock66KeysPart0 :
    case4RowsForBlock66Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock66Part0]

theorem case4SourceBlock66Rows :
    case4RangeCheck case4ActualBlockRowsOK 66 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock66.all case4RowOk) = true
  exact case4SourceBlock66RowsPart0

theorem case4SourceBlock66Keys :
    case4RangeCheck case4ActualBlockKeysOK 66 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock66.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock66KeysPart0


theorem case4SourceBlock67Enum :
    case4RangeCheck case4RowBlockCheck 67 1 = true :=
  case4BoundedRows_check 67 (by decide +kernel)

theorem case4SourceBlock67RowsPart0 : case4RowsForBlock67Part0.all case4RowOk = true := by simp [case4RowsForBlock67Part0]
theorem case4SourceBlock67KeysPart0 :
    case4RowsForBlock67Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock67Part0]

theorem case4SourceBlock67Rows :
    case4RangeCheck case4ActualBlockRowsOK 67 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock67.all case4RowOk) = true
  exact case4SourceBlock67RowsPart0

theorem case4SourceBlock67Keys :
    case4RangeCheck case4ActualBlockKeysOK 67 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock67.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock67KeysPart0


theorem case4SourceBlock68Enum :
    case4RangeCheck case4RowBlockCheck 68 1 = true :=
  case4BoundedRows_check 68 (by decide +kernel)

theorem case4SourceBlock68RowsPart0 : case4RowsForBlock68Part0.all case4RowOk = true := by simp [case4RowsForBlock68Part0]
theorem case4SourceBlock68KeysPart0 :
    case4RowsForBlock68Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock68Part0]

theorem case4SourceBlock68Rows :
    case4RangeCheck case4ActualBlockRowsOK 68 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock68.all case4RowOk) = true
  exact case4SourceBlock68RowsPart0

theorem case4SourceBlock68Keys :
    case4RangeCheck case4ActualBlockKeysOK 68 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock68.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock68KeysPart0


theorem case4SourceBlock69Enum :
    case4RangeCheck case4RowBlockCheck 69 1 = true :=
  case4BoundedRows_check 69 (by decide +kernel)

theorem case4SourceBlock69RowsPart0 : case4RowsForBlock69Part0.all case4RowOk = true := by simp [case4RowsForBlock69Part0]
theorem case4SourceBlock69KeysPart0 :
    case4RowsForBlock69Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock69Part0]

theorem case4SourceBlock69Rows :
    case4RangeCheck case4ActualBlockRowsOK 69 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock69.all case4RowOk) = true
  exact case4SourceBlock69RowsPart0

theorem case4SourceBlock69Keys :
    case4RangeCheck case4ActualBlockKeysOK 69 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock69.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock69KeysPart0


theorem case4SourceBlock70Enum :
    case4RangeCheck case4RowBlockCheck 70 1 = true :=
  case4BoundedRows_check 70 (by decide +kernel)

theorem case4SourceBlock70RowsPart0 : case4RowsForBlock70Part0.all case4RowOk = true := by simp [case4RowsForBlock70Part0]
theorem case4SourceBlock70KeysPart0 :
    case4RowsForBlock70Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock70Part0]

theorem case4SourceBlock70Rows :
    case4RangeCheck case4ActualBlockRowsOK 70 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock70.all case4RowOk) = true
  exact case4SourceBlock70RowsPart0

theorem case4SourceBlock70Keys :
    case4RangeCheck case4ActualBlockKeysOK 70 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock70.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock70KeysPart0


theorem case4SourceBlock71Enum :
    case4RangeCheck case4RowBlockCheck 71 1 = true :=
  case4BoundedRows_check 71 (by decide +kernel)

private theorem case4SourceBlock71RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 71) case4BEntry62.2) = true := by decide +kernel

theorem case4SourceBlock71RowsPart0Item0 : case4RowOk ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero case4SourceBlock71RowsPart0Item0_batch)
theorem case4SourceBlock71KeysPart0Item0 : decide (((71,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((71,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock71RowsPart0 : case4RowsForBlock71Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock71Part0, List.all_cons, List.all_nil, case4SourceBlock71RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock71KeysPart0 :
    case4RowsForBlock71Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((71,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock71KeysPart0Item0 rfl)

theorem case4SourceBlock71Rows :
    case4RangeCheck case4ActualBlockRowsOK 71 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock71.all case4RowOk) = true
  exact case4SourceBlock71RowsPart0

theorem case4SourceBlock71Keys :
    case4RangeCheck case4ActualBlockKeysOK 71 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock71.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock71KeysPart0


theorem case4SourceBlock72Enum :
    case4RangeCheck case4RowBlockCheck 72 1 = true :=
  case4BoundedRows_check 72 (by decide +kernel)

private theorem case4SourceBlock72RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry154.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry155.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart0Item0 : case4RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart0Item0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock72RowsPart0Item1 : case4RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart0Item1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock72RowsPart0Item2 : case4RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart0Item2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock72RowsPart0Item3 : case4RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart0Item3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock72RowsPart0 : case4RowsForBlock72Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part0, List.all_cons, List.all_nil, case4SourceBlock72RowsPart0Item0, case4SourceBlock72RowsPart0Item1, case4SourceBlock72RowsPart0Item2, case4SourceBlock72RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart0 :
    case4RowsForBlock72Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart0Item0 (case4BoolAndTrue case4SourceBlock72KeysPart0Item1 (case4BoolAndTrue case4SourceBlock72KeysPart0Item2 (case4BoolAndTrue case4SourceBlock72KeysPart0Item3 rfl))))

theorem case4SourceBlock72RowsPart1Item0 : case4RowOk ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart1Item0 : decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock72RowsPart1Item1 : case4RowOk ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart1Item1 : decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock72RowsPart1Item2 : case4RowOk ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart1Item2 : decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry154 case4BEntryMem154 (by decide))

theorem case4SourceBlock72RowsPart1Item3 : case4RowOk ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart1Item3 : decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry155 case4BEntryMem155 (by decide))

theorem case4SourceBlock72RowsPart1 : case4RowsForBlock72Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part1, List.all_cons, List.all_nil, case4SourceBlock72RowsPart1Item0, case4SourceBlock72RowsPart1Item1, case4SourceBlock72RowsPart1Item2, case4SourceBlock72RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart1 :
    case4RowsForBlock72Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart1Item0 (case4BoolAndTrue case4SourceBlock72KeysPart1Item1 (case4BoolAndTrue case4SourceBlock72KeysPart1Item2 (case4BoolAndTrue case4SourceBlock72KeysPart1Item3 rfl))))

private theorem case4SourceBlock72RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry156.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry157.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry158.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry159.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry161.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry163.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart2Item0 : case4RowOk ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart2Item0 : decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry156 case4BEntryMem156 (by decide))

theorem case4SourceBlock72RowsPart2Item1 : case4RowOk ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry157 case4BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart2Item1 : decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry157 case4BEntryMem157 (by decide))

theorem case4SourceBlock72RowsPart2Item2 : case4RowOk ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry158 case4BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart2Item2 : decide (((72,⟨3,0,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry158 case4BEntryMem158 (by decide))

theorem case4SourceBlock72RowsPart2Item3 : case4RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart2Item3 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock72RowsPart2 : case4RowsForBlock72Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part2, List.all_cons, List.all_nil, case4SourceBlock72RowsPart2Item0, case4SourceBlock72RowsPart2Item1, case4SourceBlock72RowsPart2Item2, case4SourceBlock72RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart2 :
    case4RowsForBlock72Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart2Item0 (case4BoolAndTrue case4SourceBlock72KeysPart2Item1 (case4BoolAndTrue case4SourceBlock72KeysPart2Item2 (case4BoolAndTrue case4SourceBlock72KeysPart2Item3 rfl))))

theorem case4SourceBlock72RowsPart3Item0 : case4RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart3Item0 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock72RowsPart3Item1 : case4RowOk ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart3Item1 : decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock72RowsPart3Item2 : case4RowOk ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart3Item2 : decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock72RowsPart3Item3 : case4RowOk ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart3Item3 : decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry163 case4BEntryMem163 (by decide))

theorem case4SourceBlock72RowsPart3 : case4RowsForBlock72Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part3, List.all_cons, List.all_nil, case4SourceBlock72RowsPart3Item0, case4SourceBlock72RowsPart3Item1, case4SourceBlock72RowsPart3Item2, case4SourceBlock72RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart3 :
    case4RowsForBlock72Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart3Item0 (case4BoolAndTrue case4SourceBlock72KeysPart3Item1 (case4BoolAndTrue case4SourceBlock72KeysPart3Item2 (case4BoolAndTrue case4SourceBlock72KeysPart3Item3 rfl))))

private theorem case4SourceBlock72RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry164.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry165.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry166.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry167.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry169.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry170.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry171.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart4Item0 : case4RowOk ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart4Item0 : decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry164 case4BEntryMem164 (by decide))

theorem case4SourceBlock72RowsPart4Item1 : case4RowOk ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart4Item1 : decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry165 case4BEntryMem165 (by decide))

theorem case4SourceBlock72RowsPart4Item2 : case4RowOk ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry166 case4BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart4Item2 : decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry166 case4BEntryMem166 (by decide))

theorem case4SourceBlock72RowsPart4Item3 : case4RowOk ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry167 case4BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart4Item3 : decide (((72,⟨3,0,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry167 case4BEntryMem167 (by decide))

theorem case4SourceBlock72RowsPart4 : case4RowsForBlock72Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part4, List.all_cons, List.all_nil, case4SourceBlock72RowsPart4Item0, case4SourceBlock72RowsPart4Item1, case4SourceBlock72RowsPart4Item2, case4SourceBlock72RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart4 :
    case4RowsForBlock72Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart4Item0 (case4BoolAndTrue case4SourceBlock72KeysPart4Item1 (case4BoolAndTrue case4SourceBlock72KeysPart4Item2 (case4BoolAndTrue case4SourceBlock72KeysPart4Item3 rfl))))

theorem case4SourceBlock72RowsPart5Item0 : case4RowOk ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart5Item0 : decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock72RowsPart5Item1 : case4RowOk ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart5Item1 : decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock72RowsPart5Item2 : case4RowOk ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart5Item2 : decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry170 case4BEntryMem170 (by decide))

theorem case4SourceBlock72RowsPart5Item3 : case4RowOk ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart5Item3 : decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry171 case4BEntryMem171 (by decide))

theorem case4SourceBlock72RowsPart5 : case4RowsForBlock72Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part5, List.all_cons, List.all_nil, case4SourceBlock72RowsPart5Item0, case4SourceBlock72RowsPart5Item1, case4SourceBlock72RowsPart5Item2, case4SourceBlock72RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart5 :
    case4RowsForBlock72Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart5Item0 (case4BoolAndTrue case4SourceBlock72KeysPart5Item1 (case4BoolAndTrue case4SourceBlock72KeysPart5Item2 (case4BoolAndTrue case4SourceBlock72KeysPart5Item3 rfl))))

private theorem case4SourceBlock72RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry172.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry173.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry174.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry175.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry176.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry177.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry178.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry179.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart6Item0 : case4RowOk ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart6Item0 : decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry172 case4BEntryMem172 (by decide))

theorem case4SourceBlock72RowsPart6Item1 : case4RowOk ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry173 case4BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart6Item1 : decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry173 case4BEntryMem173 (by decide))

theorem case4SourceBlock72RowsPart6Item2 : case4RowOk ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry174 case4BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart6Item2 : decide (((72,⟨3,0,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry174 case4BEntryMem174 (by decide))

theorem case4SourceBlock72RowsPart6Item3 : case4RowOk ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart6Item3 : decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry175 case4BEntryMem175 (by decide))

theorem case4SourceBlock72RowsPart6 : case4RowsForBlock72Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part6, List.all_cons, List.all_nil, case4SourceBlock72RowsPart6Item0, case4SourceBlock72RowsPart6Item1, case4SourceBlock72RowsPart6Item2, case4SourceBlock72RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart6 :
    case4RowsForBlock72Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart6Item0 (case4BoolAndTrue case4SourceBlock72KeysPart6Item1 (case4BoolAndTrue case4SourceBlock72KeysPart6Item2 (case4BoolAndTrue case4SourceBlock72KeysPart6Item3 rfl))))

theorem case4SourceBlock72RowsPart7Item0 : case4RowOk ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart7Item0 : decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry176 case4BEntryMem176 (by decide))

theorem case4SourceBlock72RowsPart7Item1 : case4RowOk ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart7Item1 : decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry177 case4BEntryMem177 (by decide))

theorem case4SourceBlock72RowsPart7Item2 : case4RowOk ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry178 case4BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart7Item2 : decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry178 case4BEntryMem178 (by decide))

theorem case4SourceBlock72RowsPart7Item3 : case4RowOk ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry179 case4BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart7Item3 : decide (((72,⟨3,0,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry179 case4BEntryMem179 (by decide))

theorem case4SourceBlock72RowsPart7 : case4RowsForBlock72Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part7, List.all_cons, List.all_nil, case4SourceBlock72RowsPart7Item0, case4SourceBlock72RowsPart7Item1, case4SourceBlock72RowsPart7Item2, case4SourceBlock72RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart7 :
    case4RowsForBlock72Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart7Item0 (case4BoolAndTrue case4SourceBlock72KeysPart7Item1 (case4BoolAndTrue case4SourceBlock72KeysPart7Item2 (case4BoolAndTrue case4SourceBlock72KeysPart7Item3 rfl))))

private theorem case4SourceBlock72RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry180.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry181.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry182.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry183.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry184.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry185.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry186.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry187.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart8Item0 : case4RowOk ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart8Item0 : decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry180 case4BEntryMem180 (by decide))

theorem case4SourceBlock72RowsPart8Item1 : case4RowOk ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry181 case4BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart8Item1 : decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry181 case4BEntryMem181 (by decide))

theorem case4SourceBlock72RowsPart8Item2 : case4RowOk ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry182 case4BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart8Item2 : decide (((72,⟨3,0,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry182 case4BEntryMem182 (by decide))

theorem case4SourceBlock72RowsPart8Item3 : case4RowOk ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry183 case4BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart8Item3 : decide (((72,⟨3,0,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry183 case4BEntryMem183 (by decide))

theorem case4SourceBlock72RowsPart8 : case4RowsForBlock72Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part8, List.all_cons, List.all_nil, case4SourceBlock72RowsPart8Item0, case4SourceBlock72RowsPart8Item1, case4SourceBlock72RowsPart8Item2, case4SourceBlock72RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart8 :
    case4RowsForBlock72Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart8Item0 (case4BoolAndTrue case4SourceBlock72KeysPart8Item1 (case4BoolAndTrue case4SourceBlock72KeysPart8Item2 (case4BoolAndTrue case4SourceBlock72KeysPart8Item3 rfl))))

theorem case4SourceBlock72RowsPart9Item0 : case4RowOk ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart9Item0 : decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock72RowsPart9Item1 : case4RowOk ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart9Item1 : decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry185 case4BEntryMem185 (by decide))

theorem case4SourceBlock72RowsPart9Item2 : case4RowOk ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart9Item2 : decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry186 case4BEntryMem186 (by decide))

theorem case4SourceBlock72RowsPart9Item3 : case4RowOk ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart9Item3 : decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry187 case4BEntryMem187 (by decide))

theorem case4SourceBlock72RowsPart9 : case4RowsForBlock72Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part9, List.all_cons, List.all_nil, case4SourceBlock72RowsPart9Item0, case4SourceBlock72RowsPart9Item1, case4SourceBlock72RowsPart9Item2, case4SourceBlock72RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart9 :
    case4RowsForBlock72Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart9Item0 (case4BoolAndTrue case4SourceBlock72KeysPart9Item1 (case4BoolAndTrue case4SourceBlock72KeysPart9Item2 (case4BoolAndTrue case4SourceBlock72KeysPart9Item3 rfl))))

private theorem case4SourceBlock72RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry188.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry189.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry190.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry191.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry192.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry193.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry194.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry195.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart10Item0 : case4RowOk ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry188 case4BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart10Item0 : decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry188 case4BEntryMem188 (by decide))

theorem case4SourceBlock72RowsPart10Item1 : case4RowOk ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry189 case4BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart10Item1 : decide (((72,⟨3,0,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry189 case4BEntryMem189 (by decide))

theorem case4SourceBlock72RowsPart10Item2 : case4RowOk ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart10Item2 : decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry190 case4BEntryMem190 (by decide))

theorem case4SourceBlock72RowsPart10Item3 : case4RowOk ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart10Item3 : decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry191 case4BEntryMem191 (by decide))

theorem case4SourceBlock72RowsPart10 : case4RowsForBlock72Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part10, List.all_cons, List.all_nil, case4SourceBlock72RowsPart10Item0, case4SourceBlock72RowsPart10Item1, case4SourceBlock72RowsPart10Item2, case4SourceBlock72RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart10 :
    case4RowsForBlock72Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart10Item0 (case4BoolAndTrue case4SourceBlock72KeysPart10Item1 (case4BoolAndTrue case4SourceBlock72KeysPart10Item2 (case4BoolAndTrue case4SourceBlock72KeysPart10Item3 rfl))))

theorem case4SourceBlock72RowsPart11Item0 : case4RowOk ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry192 case4BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart11Item0 : decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry192 case4BEntryMem192 (by decide))

theorem case4SourceBlock72RowsPart11Item1 : case4RowOk ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry193 case4BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart11Item1 : decide (((72,⟨3,0,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry193 case4BEntryMem193 (by decide))

theorem case4SourceBlock72RowsPart11Item2 : case4RowOk ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry194 case4BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart11Item2 : decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry194 case4BEntryMem194 (by decide))

theorem case4SourceBlock72RowsPart11Item3 : case4RowOk ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry195 case4BEntryMem195
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart11Item3 : decide (((72,⟨3,0,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry195 case4BEntryMem195 (by decide))

theorem case4SourceBlock72RowsPart11 : case4RowsForBlock72Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part11, List.all_cons, List.all_nil, case4SourceBlock72RowsPart11Item0, case4SourceBlock72RowsPart11Item1, case4SourceBlock72RowsPart11Item2, case4SourceBlock72RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart11 :
    case4RowsForBlock72Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart11Item0 (case4BoolAndTrue case4SourceBlock72KeysPart11Item1 (case4BoolAndTrue case4SourceBlock72KeysPart11Item2 (case4BoolAndTrue case4SourceBlock72KeysPart11Item3 rfl))))

private theorem case4SourceBlock72RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry196.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry197.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry198.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry199.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry200.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry201.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry202.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry203.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart12Item0 : case4RowOk ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry196 case4BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart12Item0 : decide (((72,⟨3,0,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry196 case4BEntryMem196 (by decide))

theorem case4SourceBlock72RowsPart12Item1 : case4RowOk ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart12Item1 : decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry197 case4BEntryMem197 (by decide))

theorem case4SourceBlock72RowsPart12Item2 : case4RowOk ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart12Item2 : decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry198 case4BEntryMem198 (by decide))

theorem case4SourceBlock72RowsPart12Item3 : case4RowOk ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart12Item3 : decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry199 case4BEntryMem199 (by decide))

theorem case4SourceBlock72RowsPart12 : case4RowsForBlock72Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part12, List.all_cons, List.all_nil, case4SourceBlock72RowsPart12Item0, case4SourceBlock72RowsPart12Item1, case4SourceBlock72RowsPart12Item2, case4SourceBlock72RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart12 :
    case4RowsForBlock72Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart12Item0 (case4BoolAndTrue case4SourceBlock72KeysPart12Item1 (case4BoolAndTrue case4SourceBlock72KeysPart12Item2 (case4BoolAndTrue case4SourceBlock72KeysPart12Item3 rfl))))

theorem case4SourceBlock72RowsPart13Item0 : case4RowOk ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart13Item0 : decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry200 case4BEntryMem200 (by decide))

theorem case4SourceBlock72RowsPart13Item1 : case4RowOk ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry201 case4BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart13Item1 : decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry201 case4BEntryMem201 (by decide))

theorem case4SourceBlock72RowsPart13Item2 : case4RowOk ((72,⟨3,0,2,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry202 case4BEntryMem202
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart13Item2 : decide (((72,⟨3,0,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry202 case4BEntryMem202 (by decide))

theorem case4SourceBlock72RowsPart13Item3 : case4RowOk ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart13Item3 : decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry203 case4BEntryMem203 (by decide))

theorem case4SourceBlock72RowsPart13 : case4RowsForBlock72Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part13, List.all_cons, List.all_nil, case4SourceBlock72RowsPart13Item0, case4SourceBlock72RowsPart13Item1, case4SourceBlock72RowsPart13Item2, case4SourceBlock72RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart13 :
    case4RowsForBlock72Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart13Item0 (case4BoolAndTrue case4SourceBlock72KeysPart13Item1 (case4BoolAndTrue case4SourceBlock72KeysPart13Item2 (case4BoolAndTrue case4SourceBlock72KeysPart13Item3 rfl))))

private theorem case4SourceBlock72RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry204.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry205.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry206.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry207.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry208.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry209.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart14Item0 : case4RowOk ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart14Item0 : decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry204 case4BEntryMem204 (by decide))

theorem case4SourceBlock72RowsPart14Item1 : case4RowOk ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry205 case4BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart14Item1 : decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry205 case4BEntryMem205 (by decide))

theorem case4SourceBlock72RowsPart14Item2 : case4RowOk ((72,⟨3,0,2,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry206 case4BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart14Item2 : decide (((72,⟨3,0,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry206 case4BEntryMem206 (by decide))

theorem case4SourceBlock72RowsPart14Item3 : case4RowOk ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry207 case4BEntryMem207
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart14Item3 : decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry207 case4BEntryMem207 (by decide))

theorem case4SourceBlock72RowsPart14 : case4RowsForBlock72Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part14, List.all_cons, List.all_nil, case4SourceBlock72RowsPart14Item0, case4SourceBlock72RowsPart14Item1, case4SourceBlock72RowsPart14Item2, case4SourceBlock72RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart14 :
    case4RowsForBlock72Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart14Item0 (case4BoolAndTrue case4SourceBlock72KeysPart14Item1 (case4BoolAndTrue case4SourceBlock72KeysPart14Item2 (case4BoolAndTrue case4SourceBlock72KeysPart14Item3 rfl))))

theorem case4SourceBlock72RowsPart15Item0 : case4RowOk ((72,⟨3,0,2,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry208 case4BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart15Item0 : decide (((72,⟨3,0,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry208 case4BEntryMem208 (by decide))

theorem case4SourceBlock72RowsPart15Item1 : case4RowOk ((72,⟨3,0,3,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,0,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry209 case4BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart15Item1 : decide (((72,⟨3,0,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,0,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry209 case4BEntryMem209 (by decide))

theorem case4SourceBlock72RowsPart15Item2 : case4RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart15Item2 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock72RowsPart15Item3 : case4RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart15Item3 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock72RowsPart15 : case4RowsForBlock72Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part15, List.all_cons, List.all_nil, case4SourceBlock72RowsPart15Item0, case4SourceBlock72RowsPart15Item1, case4SourceBlock72RowsPart15Item2, case4SourceBlock72RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart15 :
    case4RowsForBlock72Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,0,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,0,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart15Item0 (case4BoolAndTrue case4SourceBlock72KeysPart15Item1 (case4BoolAndTrue case4SourceBlock72KeysPart15Item2 (case4BoolAndTrue case4SourceBlock72KeysPart15Item3 rfl))))

private theorem case4SourceBlock72RowsPart16Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry215.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry219.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart16Item0 : case4RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart16Item0 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock72RowsPart16Item1 : case4RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart16Item1 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock72RowsPart16Item2 : case4RowOk ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart16Item2 : decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock72RowsPart16Item3 : case4RowOk ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart16Item3 : decide (((72,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock72RowsPart16 : case4RowsForBlock72Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part16, List.all_cons, List.all_nil, case4SourceBlock72RowsPart16Item0, case4SourceBlock72RowsPart16Item1, case4SourceBlock72RowsPart16Item2, case4SourceBlock72RowsPart16Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart16 :
    case4RowsForBlock72Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart16Item0 (case4BoolAndTrue case4SourceBlock72KeysPart16Item1 (case4BoolAndTrue case4SourceBlock72KeysPart16Item2 (case4BoolAndTrue case4SourceBlock72KeysPart16Item3 rfl))))

theorem case4SourceBlock72RowsPart17Item0 : case4RowOk ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart17Item0 : decide (((72,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock72RowsPart17Item1 : case4RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart17Item1 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock72RowsPart17Item2 : case4RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart17Item2 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock72RowsPart17Item3 : case4RowOk ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart16Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart17Item3 : decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock72RowsPart17 : case4RowsForBlock72Part17.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part17, List.all_cons, List.all_nil, case4SourceBlock72RowsPart17Item0, case4SourceBlock72RowsPart17Item1, case4SourceBlock72RowsPart17Item2, case4SourceBlock72RowsPart17Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart17 :
    case4RowsForBlock72Part17.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart17Item0 (case4BoolAndTrue case4SourceBlock72KeysPart17Item1 (case4BoolAndTrue case4SourceBlock72KeysPart17Item2 (case4BoolAndTrue case4SourceBlock72KeysPart17Item3 rfl))))

private theorem case4SourceBlock72RowsPart18Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry221.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry223.2))) && (((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry225.2)) && ((sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry226.2) && (sparseRow (case4LookupBlock case4BlockCache 72) case4BEntry227.2)))) = true := by decide +kernel

theorem case4SourceBlock72RowsPart18Item0 : case4RowOk ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).1).1).1)
theorem case4SourceBlock72KeysPart18Item0 : decide (((72,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock72RowsPart18Item1 : case4RowOk ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).1).1).2)
theorem case4SourceBlock72KeysPart18Item1 : decide (((72,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock72RowsPart18Item2 : case4RowOk ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).1).2).1)
theorem case4SourceBlock72KeysPart18Item2 : decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock72RowsPart18Item3 : case4RowOk ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).1).2).2)
theorem case4SourceBlock72KeysPart18Item3 : decide (((72,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock72RowsPart18 : case4RowsForBlock72Part18.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part18, List.all_cons, List.all_nil, case4SourceBlock72RowsPart18Item0, case4SourceBlock72RowsPart18Item1, case4SourceBlock72RowsPart18Item2, case4SourceBlock72RowsPart18Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart18 :
    case4RowsForBlock72Part18.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart18Item0 (case4BoolAndTrue case4SourceBlock72KeysPart18Item1 (case4BoolAndTrue case4SourceBlock72KeysPart18Item2 (case4BoolAndTrue case4SourceBlock72KeysPart18Item3 rfl))))

theorem case4SourceBlock72RowsPart19Item0 : case4RowOk ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).2).1).1)
theorem case4SourceBlock72KeysPart19Item0 : decide (((72,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock72RowsPart19Item1 : case4RowOk ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).2).1).2)
theorem case4SourceBlock72KeysPart19Item1 : decide (((72,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock72RowsPart19Item2 : case4RowOk ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).2).2).1)
theorem case4SourceBlock72KeysPart19Item2 : decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry226 case4BEntryMem226 (by decide))

theorem case4SourceBlock72RowsPart19Item3 : case4RowOk ((72,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((72,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock72RowsPart18Item0_batch).2).2).2)
theorem case4SourceBlock72KeysPart19Item3 : decide (((72,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((72,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry227 case4BEntryMem227 (by decide))

theorem case4SourceBlock72RowsPart19 : case4RowsForBlock72Part19.all case4RowOk = true := by
  simp only [case4RowsForBlock72Part19, List.all_cons, List.all_nil, case4SourceBlock72RowsPart19Item0, case4SourceBlock72RowsPart19Item1, case4SourceBlock72RowsPart19Item2, case4SourceBlock72RowsPart19Item3, Bool.true_and]

theorem case4SourceBlock72KeysPart19 :
    case4RowsForBlock72Part19.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((72,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((72,⟨3,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock72KeysPart19Item0 (case4BoolAndTrue case4SourceBlock72KeysPart19Item1 (case4BoolAndTrue case4SourceBlock72KeysPart19Item2 (case4BoolAndTrue case4SourceBlock72KeysPart19Item3 rfl))))

theorem case4SourceBlock72Rows :
    case4RangeCheck case4ActualBlockRowsOK 72 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock72.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock72RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock72RowsPart0 p hp

theorem case4SourceBlock72Keys :
    case4RangeCheck case4ActualBlockKeysOK 72 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock72.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock72 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock72KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock72KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
