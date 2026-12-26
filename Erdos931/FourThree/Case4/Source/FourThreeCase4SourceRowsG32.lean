module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock135Enum :
    case4RangeCheck case4RowBlockCheck 135 1 = true := by decide +kernel

theorem case4SourceBlock135RowsPart0 : case4RowsForBlock135Part0.all case4RowOk = true := by simp [case4RowsForBlock135Part0]
theorem case4SourceBlock135KeysPart0 :
    case4RowsForBlock135Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock135Part0]

theorem case4SourceBlock135Rows :
    case4RangeCheck case4ActualBlockRowsOK 135 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock135.all case4RowOk) = true
  exact case4SourceBlock135RowsPart0

theorem case4SourceBlock135Keys :
    case4RangeCheck case4ActualBlockKeysOK 135 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock135.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock135KeysPart0


theorem case4SourceBlock136Enum :
    case4RangeCheck case4RowBlockCheck 136 1 = true := by decide +kernel

theorem case4SourceBlock136RowsPart0Item0 : case4RowOk ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (by decide +kernel)
theorem case4SourceBlock136KeysPart0Item0 : decide (((136,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((136,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock136RowsPart0 : case4RowsForBlock136Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock136Part0, List.all_cons, List.all_nil, case4SourceBlock136RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock136KeysPart0 :
    case4RowsForBlock136Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((136,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock136KeysPart0Item0 rfl)

theorem case4SourceBlock136Rows :
    case4RangeCheck case4ActualBlockRowsOK 136 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock136.all case4RowOk) = true
  exact case4SourceBlock136RowsPart0

theorem case4SourceBlock136Keys :
    case4RangeCheck case4ActualBlockKeysOK 136 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock136.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock136KeysPart0


theorem case4SourceBlock137Enum :
    case4RangeCheck case4RowBlockCheck 137 1 = true := by decide +kernel

theorem case4SourceBlock137RowsPart0Item0 : case4RowOk ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (by decide +kernel)
theorem case4SourceBlock137KeysPart0Item0 : decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock137RowsPart0Item1 : case4RowOk ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (by decide +kernel)
theorem case4SourceBlock137KeysPart0Item1 : decide (((137,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((137,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock137RowsPart0 : case4RowsForBlock137Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock137Part0, List.all_cons, List.all_nil, case4SourceBlock137RowsPart0Item0, case4SourceBlock137RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock137KeysPart0 :
    case4RowsForBlock137Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((137,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock137KeysPart0Item0 (case4BoolAndTrue case4SourceBlock137KeysPart0Item1 rfl))

theorem case4SourceBlock137Rows :
    case4RangeCheck case4ActualBlockRowsOK 137 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock137.all case4RowOk) = true
  exact case4SourceBlock137RowsPart0

theorem case4SourceBlock137Keys :
    case4RangeCheck case4ActualBlockKeysOK 137 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock137.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock137KeysPart0


theorem case4SourceBlock138Enum :
    case4RangeCheck case4RowBlockCheck 138 1 = true := by decide +kernel

theorem case4SourceBlock138RowsPart0 : case4RowsForBlock138Part0.all case4RowOk = true := by simp [case4RowsForBlock138Part0]
theorem case4SourceBlock138KeysPart0 :
    case4RowsForBlock138Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock138Part0]

theorem case4SourceBlock138Rows :
    case4RangeCheck case4ActualBlockRowsOK 138 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock138.all case4RowOk) = true
  exact case4SourceBlock138RowsPart0

theorem case4SourceBlock138Keys :
    case4RangeCheck case4ActualBlockKeysOK 138 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock138.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock138KeysPart0


theorem case4SourceBlock139Enum :
    case4RangeCheck case4RowBlockCheck 139 1 = true := by decide +kernel

theorem case4SourceBlock139RowsPart0 : case4RowsForBlock139Part0.all case4RowOk = true := by simp [case4RowsForBlock139Part0]
theorem case4SourceBlock139KeysPart0 :
    case4RowsForBlock139Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock139Part0]

theorem case4SourceBlock139Rows :
    case4RangeCheck case4ActualBlockRowsOK 139 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock139.all case4RowOk) = true
  exact case4SourceBlock139RowsPart0

theorem case4SourceBlock139Keys :
    case4RangeCheck case4ActualBlockKeysOK 139 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock139.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock139KeysPart0


theorem case4SourceBlock140Enum :
    case4RangeCheck case4RowBlockCheck 140 1 = true := by decide +kernel

theorem case4SourceBlock140RowsPart0 : case4RowsForBlock140Part0.all case4RowOk = true := by simp [case4RowsForBlock140Part0]
theorem case4SourceBlock140KeysPart0 :
    case4RowsForBlock140Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock140Part0]

theorem case4SourceBlock140Rows :
    case4RangeCheck case4ActualBlockRowsOK 140 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock140.all case4RowOk) = true
  exact case4SourceBlock140RowsPart0

theorem case4SourceBlock140Keys :
    case4RangeCheck case4ActualBlockKeysOK 140 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock140.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock140KeysPart0


theorem case4SourceBlock141Enum :
    case4RangeCheck case4RowBlockCheck 141 1 = true := by decide +kernel

theorem case4SourceBlock141RowsPart0 : case4RowsForBlock141Part0.all case4RowOk = true := by simp [case4RowsForBlock141Part0]
theorem case4SourceBlock141KeysPart0 :
    case4RowsForBlock141Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock141Part0]

theorem case4SourceBlock141Rows :
    case4RangeCheck case4ActualBlockRowsOK 141 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock141.all case4RowOk) = true
  exact case4SourceBlock141RowsPart0

theorem case4SourceBlock141Keys :
    case4RangeCheck case4ActualBlockKeysOK 141 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock141.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock141KeysPart0


theorem case4SourceBlock142Enum :
    case4RangeCheck case4RowBlockCheck 142 1 = true := by decide +kernel

theorem case4SourceBlock142RowsPart0 : case4RowsForBlock142Part0.all case4RowOk = true := by simp [case4RowsForBlock142Part0]
theorem case4SourceBlock142KeysPart0 :
    case4RowsForBlock142Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock142Part0]

theorem case4SourceBlock142Rows :
    case4RangeCheck case4ActualBlockRowsOK 142 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock142.all case4RowOk) = true
  exact case4SourceBlock142RowsPart0

theorem case4SourceBlock142Keys :
    case4RangeCheck case4ActualBlockKeysOK 142 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock142.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock142KeysPart0


theorem case4SourceBlock143Enum :
    case4RangeCheck case4RowBlockCheck 143 1 = true := by decide +kernel

theorem case4SourceBlock143RowsPart0Item0 : case4RowOk ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (by decide +kernel)
theorem case4SourceBlock143KeysPart0Item0 : decide (((143,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((143,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock143RowsPart0 : case4RowsForBlock143Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock143Part0, List.all_cons, List.all_nil, case4SourceBlock143RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock143KeysPart0 :
    case4RowsForBlock143Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((143,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock143KeysPart0Item0 rfl)

theorem case4SourceBlock143Rows :
    case4RangeCheck case4ActualBlockRowsOK 143 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock143.all case4RowOk) = true
  exact case4SourceBlock143RowsPart0

theorem case4SourceBlock143Keys :
    case4RangeCheck case4ActualBlockKeysOK 143 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock143.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock143KeysPart0

end Conjectures.Erdos.P931.FourThree
