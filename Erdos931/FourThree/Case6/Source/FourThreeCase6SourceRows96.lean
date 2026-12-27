module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock96Enum :
    case6RangeCheck case6RowBlockCheck 96 1 = true :=
  case6BoundedRows_check 96 (by decide +kernel)

theorem case6SourceBlock96RowsPart0 : case6RowsForBlock96Part0.all case6RowOk = true := by simp [case6RowsForBlock96Part0]
theorem case6SourceBlock96KeysPart0 :
    case6RowsForBlock96Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock96Part0]

theorem case6SourceBlock96Rows :
    case6RangeCheck case6ActualBlockRowsOK 96 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock96.all case6RowOk) = true
  exact case6SourceBlock96RowsPart0

theorem case6SourceBlock96Keys :
    case6RangeCheck case6ActualBlockKeysOK 96 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock96.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock96KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock97Enum :
    case6RangeCheck case6RowBlockCheck 97 1 = true :=
  case6BoundedRows_check 97 (by decide +kernel)

theorem case6SourceBlock97RowsPart0 : case6RowsForBlock97Part0.all case6RowOk = true := by simp [case6RowsForBlock97Part0]
theorem case6SourceBlock97KeysPart0 :
    case6RowsForBlock97Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock97Part0]

theorem case6SourceBlock97Rows :
    case6RangeCheck case6ActualBlockRowsOK 97 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock97.all case6RowOk) = true
  exact case6SourceBlock97RowsPart0

theorem case6SourceBlock97Keys :
    case6RangeCheck case6ActualBlockKeysOK 97 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock97.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock97KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock98Enum :
    case6RangeCheck case6RowBlockCheck 98 1 = true :=
  case6BoundedRows_check 98 (by decide +kernel)

theorem case6SourceBlock98RowsPart0 : case6RowsForBlock98Part0.all case6RowOk = true := by simp [case6RowsForBlock98Part0]
theorem case6SourceBlock98KeysPart0 :
    case6RowsForBlock98Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  simp [case6RowsForBlock98Part0]

theorem case6SourceBlock98Rows :
    case6RangeCheck case6ActualBlockRowsOK 98 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock98.all case6RowOk) = true
  exact case6SourceBlock98RowsPart0

theorem case6SourceBlock98Keys :
    case6RangeCheck case6ActualBlockKeysOK 98 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock98.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock98KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock99Enum :
    case6RangeCheck case6RowBlockCheck 99 1 = true :=
  case6BoundedRows_check 99 (by decide +kernel)

private theorem case6SourceBlock99RowsPart0Item0_batch :
    (sparseRow (case6LookupBlock case6BlockCache 99) case6BEntry177.2) = true := by decide +kernel

theorem case6SourceBlock99RowsPart0Item0 : case6RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177
    (by decide) (sparseRow_zero case6SourceBlock99RowsPart0Item0_batch)
theorem case6SourceBlock99KeysPart0Item0 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry177 case6BEntryMem177 (by decide))

theorem case6SourceBlock99RowsPart0 : case6RowsForBlock99Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock99Part0, List.all_cons, List.all_nil, case6SourceBlock99RowsPart0Item0, Bool.true_and]

theorem case6SourceBlock99KeysPart0 :
    case6RowsForBlock99Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock99KeysPart0Item0 rfl)

theorem case6SourceBlock99Rows :
    case6RangeCheck case6ActualBlockRowsOK 99 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock99.all case6RowOk) = true
  exact case6SourceBlock99RowsPart0

theorem case6SourceBlock99Keys :
    case6RangeCheck case6ActualBlockKeysOK 99 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock99.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock99KeysPart0

end Conjectures.Erdos.P931.FourThree
