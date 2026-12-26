module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock31Enum :
    case6RangeCheck case6RowBlockCheck 31 1 = true := by decide +kernel

theorem case6SourceBlock31RowsPart0Item0 : case6RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (by decide +kernel)
theorem case6SourceBlock31KeysPart0Item0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock31RowsPart0Item1 : case6RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (by decide +kernel)
theorem case6SourceBlock31KeysPart0Item1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock31RowsPart0Item2 : case6RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (by decide +kernel)
theorem case6SourceBlock31KeysPart0Item2 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock31RowsPart0 : case6RowsForBlock31Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock31Part0, List.all_cons, List.all_nil, case6SourceBlock31RowsPart0Item0, case6SourceBlock31RowsPart0Item1, case6SourceBlock31RowsPart0Item2, Bool.true_and]

theorem case6SourceBlock31KeysPart0 :
    case6RowsForBlock31Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock31KeysPart0Item0 (case6BoolAndTrue case6SourceBlock31KeysPart0Item1 (case6BoolAndTrue case6SourceBlock31KeysPart0Item2 rfl)))

theorem case6SourceBlock31Rows :
    case6RangeCheck case6ActualBlockRowsOK 31 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock31.all case6RowOk) = true
  exact case6SourceBlock31RowsPart0

theorem case6SourceBlock31Keys :
    case6RangeCheck case6ActualBlockKeysOK 31 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock31.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock31KeysPart0

end Conjectures.Erdos.P931.FourThree
