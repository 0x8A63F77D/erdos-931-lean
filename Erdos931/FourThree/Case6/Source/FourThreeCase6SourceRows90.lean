module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock90Enum :
    case6RangeCheck case6RowBlockCheck 90 1 = true :=
  case6BoundedRows_check 90 (by decide +kernel)

private theorem case6SourceBlock90RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 90) case6BEntry118.2) && (sparseRow (case6LookupBlock case6BlockCache 90) case6BEntry119.2)) = true := by decide +kernel

theorem case6SourceBlock90RowsPart0Item0 : case6RowOk ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock90RowsPart0Item0_batch).1)
theorem case6SourceBlock90KeysPart0Item0 : decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((90,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock90RowsPart0Item1 : case6RowOk ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock90RowsPart0Item0_batch).2)
theorem case6SourceBlock90KeysPart0Item1 : decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((90,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry119 case6BEntryMem119 (by decide))

theorem case6SourceBlock90RowsPart0 : case6RowsForBlock90Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock90Part0, List.all_cons, List.all_nil, case6SourceBlock90RowsPart0Item0, case6SourceBlock90RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock90KeysPart0 :
    case6RowsForBlock90Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((90,⟨3,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock90KeysPart0Item0 (case6BoolAndTrue case6SourceBlock90KeysPart0Item1 rfl))

theorem case6SourceBlock90Rows :
    case6RangeCheck case6ActualBlockRowsOK 90 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock90.all case6RowOk) = true
  exact case6SourceBlock90RowsPart0

theorem case6SourceBlock90Keys :
    case6RangeCheck case6ActualBlockKeysOK 90 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock90.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock90KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock91Enum :
    case6RangeCheck case6RowBlockCheck 91 1 = true :=
  case6BoundedRows_check 91 (by decide +kernel)

theorem case6SourceBlock91RowsPart0 : case6RowsForBlock91Part0.all case6RowOk = true := by simp [case6RowsForBlock91Part0]
theorem case6SourceBlock91KeysPart0 :
    case6RowsForBlock91Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock91Part0]

theorem case6SourceBlock91Rows :
    case6RangeCheck case6ActualBlockRowsOK 91 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock91.all case6RowOk) = true
  exact case6SourceBlock91RowsPart0

theorem case6SourceBlock91Keys :
    case6RangeCheck case6ActualBlockKeysOK 91 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock91.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock91KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock92Enum :
    case6RangeCheck case6RowBlockCheck 92 1 = true :=
  case6BoundedRows_check 92 (by decide +kernel)

theorem case6SourceBlock92RowsPart0 : case6RowsForBlock92Part0.all case6RowOk = true := by simp [case6RowsForBlock92Part0]
theorem case6SourceBlock92KeysPart0 :
    case6RowsForBlock92Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock92Part0]

theorem case6SourceBlock92Rows :
    case6RangeCheck case6ActualBlockRowsOK 92 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock92.all case6RowOk) = true
  exact case6SourceBlock92RowsPart0

theorem case6SourceBlock92Keys :
    case6RangeCheck case6ActualBlockKeysOK 92 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock92.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock92KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock93Enum :
    case6RangeCheck case6RowBlockCheck 93 1 = true :=
  case6BoundedRows_check 93 (by decide +kernel)

private theorem case6SourceBlock93RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 93) case6BEntry177.2) = true := by decide +kernel

theorem case6SourceBlock93RowsPart0Item0 : case6RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero case6SourceBlock93RowsPart0Item0_batch)
theorem case6SourceBlock93KeysPart0Item0 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock93RowsPart0 : case6RowsForBlock93Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock93Part0, List.all_cons, List.all_nil, case6SourceBlock93RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock93KeysPart0 :
    case6RowsForBlock93Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock93KeysPart0Item0 rfl)

theorem case6SourceBlock93Rows :
    case6RangeCheck case6ActualBlockRowsOK 93 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock93.all case6RowOk) = true
  exact case6SourceBlock93RowsPart0

theorem case6SourceBlock93Keys :
    case6RangeCheck case6ActualBlockKeysOK 93 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock93.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock93KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock94Enum :
    case6RangeCheck case6RowBlockCheck 94 1 = true :=
  case6BoundedRows_check 94 (by decide +kernel)

private theorem case6SourceBlock94RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 94) case6BEntry177.2) && (sparseRow (case6LookupBlock case6BlockCache 94) case6BEntry178.2)) = true := by decide +kernel

theorem case6SourceBlock94RowsPart0Item0 : case6RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock94RowsPart0Item0_batch).1)
theorem case6SourceBlock94KeysPart0Item0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock94RowsPart0Item1 : case6RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock94RowsPart0Item0_batch).2)
theorem case6SourceBlock94KeysPart0Item1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry178 case6BEntryMem178 (by decide))

theorem case6SourceBlock94RowsPart0 : case6RowsForBlock94Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock94Part0, List.all_cons, List.all_nil, case6SourceBlock94RowsPart0Item0, case6SourceBlock94RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock94KeysPart0 :
    case6RowsForBlock94Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock94KeysPart0Item0 (case6BoolAndTrue case6SourceBlock94KeysPart0Item1 rfl))

theorem case6SourceBlock94Rows :
    case6RangeCheck case6ActualBlockRowsOK 94 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock94.all case6RowOk) = true
  exact case6SourceBlock94RowsPart0

theorem case6SourceBlock94Keys :
    case6RangeCheck case6ActualBlockKeysOK 94 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock94.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock94KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock95Enum :
    case6RangeCheck case6RowBlockCheck 95 1 = true :=
  case6BoundedRows_check 95 (by decide +kernel)

private theorem case6SourceBlock95RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 95) case6BEntry118.2) = true := by decide +kernel

theorem case6SourceBlock95RowsPart0Item0 : case6RowOk ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118
    (by decide) (sparseRow_zero case6SourceBlock95RowsPart0Item0_batch)
theorem case6SourceBlock95KeysPart0Item0 : decide (((95,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry118 case6BEntryMem118 (by decide))

theorem case6SourceBlock95RowsPart0 : case6RowsForBlock95Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock95Part0, List.all_cons, List.all_nil, case6SourceBlock95RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock95KeysPart0 :
    case6RowsForBlock95Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock95KeysPart0Item0 rfl)

theorem case6SourceBlock95Rows :
    case6RangeCheck case6ActualBlockRowsOK 95 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock95.all case6RowOk) = true
  exact case6SourceBlock95RowsPart0

theorem case6SourceBlock95Keys :
    case6RangeCheck case6ActualBlockKeysOK 95 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock95.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock95KeysPart0

end Conjectures.Erdos.P931.FourThree
