module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock30Enum :
    case6RangeCheck case6RowBlockCheck 30 1 = true :=
  case6BoundedRows_check 30 (by decide +kernel)

private theorem case6SourceBlock30RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry0.2) && ((sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry1.2) && (sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry2.2))) && (((sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry3.2) && (sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry10.2)) && ((sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 30) case6BEntry30.2)))) = true := by decide +kernel

theorem case6SourceBlock30RowsPart0Item0 : case6RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).1).1)
theorem case6SourceBlock30KeysPart0Item0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock30RowsPart0Item1 : case6RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock30KeysPart0Item1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock30RowsPart0Item2 : case6RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock30KeysPart0Item2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock30RowsPart0Item3 : case6RowOk ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock30KeysPart0Item3 : decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock30RowsPart0 : case6RowsForBlock30Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock30Part0, List.all_cons, List.all_nil, case6SourceBlock30RowsPart0Item0, case6SourceBlock30RowsPart0Item1, case6SourceBlock30RowsPart0Item2, case6SourceBlock30RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock30KeysPart0 :
    case6RowsForBlock30Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock30KeysPart0Item0 (case6BoolAndTrue case6SourceBlock30KeysPart0Item1 (case6BoolAndTrue case6SourceBlock30KeysPart0Item2 (case6BoolAndTrue case6SourceBlock30KeysPart0Item3 rfl))))

theorem case6SourceBlock30RowsPart1Item0 : case6RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock30KeysPart1Item0 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock30RowsPart1Item1 : case6RowOk ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock30KeysPart1Item1 : decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock30RowsPart1Item2 : case6RowOk ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock30RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock30KeysPart1Item2 : decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock30RowsPart1 : case6RowsForBlock30Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock30Part1, List.all_cons, List.all_nil, case6SourceBlock30RowsPart1Item0, case6SourceBlock30RowsPart1Item1, case6SourceBlock30RowsPart1Item2, Bool.true_and]

theorem case6SourceBlock30KeysPart1 :
    case6RowsForBlock30Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock30KeysPart1Item0 (case6BoolAndTrue case6SourceBlock30KeysPart1Item1 (case6BoolAndTrue case6SourceBlock30KeysPart1Item2 rfl)))

theorem case6SourceBlock30Rows :
    case6RangeCheck case6ActualBlockRowsOK 30 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock30.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock30RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock30RowsPart0 p hp

theorem case6SourceBlock30Keys :
    case6RangeCheck case6ActualBlockKeysOK 30 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock30.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock30KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock30KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock31Enum :
    case6RangeCheck case6RowBlockCheck 31 1 = true :=
  case6BoundedRows_check 31 (by decide +kernel)

private theorem case6SourceBlock31RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 31) case6BEntry0.2) && ((sparseRow (case6LookupBlock case6BlockCache 31) case6BEntry1.2) && (sparseRow (case6LookupBlock case6BlockCache 31) case6BEntry59.2))) = true := by decide +kernel

theorem case6SourceBlock31RowsPart0Item0 : case6RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock31RowsPart0Item0_batch).1)
theorem case6SourceBlock31KeysPart0Item0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock31RowsPart0Item1 : case6RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock31RowsPart0Item0_batch).2).1)
theorem case6SourceBlock31KeysPart0Item1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock31RowsPart0Item2 : case6RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock31RowsPart0Item0_batch).2).2)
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

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock32Enum :
    case6RangeCheck case6RowBlockCheck 32 1 = true :=
  case6BoundedRows_check 32 (by decide +kernel)

private theorem case6SourceBlock32RowsPart0Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 32) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 32) case6BEntry60.2)) = true := by decide +kernel

theorem case6SourceBlock32RowsPart0Item0 : case6RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock32RowsPart0Item0_batch).1)
theorem case6SourceBlock32KeysPart0Item0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock32RowsPart0Item1 : case6RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock32RowsPart0Item0_batch).2)
theorem case6SourceBlock32KeysPart0Item1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock32RowsPart0 : case6RowsForBlock32Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock32Part0, List.all_cons, List.all_nil, case6SourceBlock32RowsPart0Item0, case6SourceBlock32RowsPart0Item1, Bool.true_and]

theorem case6SourceBlock32KeysPart0 :
    case6RowsForBlock32Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock32KeysPart0Item0 (case6BoolAndTrue case6SourceBlock32KeysPart0Item1 rfl))

theorem case6SourceBlock32Rows :
    case6RangeCheck case6ActualBlockRowsOK 32 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock32.all case6RowOk) = true
  exact case6SourceBlock32RowsPart0

theorem case6SourceBlock32Keys :
    case6RangeCheck case6ActualBlockKeysOK 32 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock32.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock32KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock33Enum :
    case6RangeCheck case6RowBlockCheck 33 1 = true :=
  case6BoundedRows_check 33 (by decide +kernel)

private theorem case6SourceBlock33RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 33) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 33) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 33) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 33) case6BEntry65.2))) = true := by decide +kernel

theorem case6SourceBlock33RowsPart0Item0 : case6RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock33RowsPart0Item0_batch).1).1)
theorem case6SourceBlock33KeysPart0Item0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock33RowsPart0Item1 : case6RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock33RowsPart0Item0_batch).1).2)
theorem case6SourceBlock33KeysPart0Item1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock33RowsPart0Item2 : case6RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock33RowsPart0Item0_batch).2).1)
theorem case6SourceBlock33KeysPart0Item2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock33RowsPart0Item3 : case6RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock33RowsPart0Item0_batch).2).2)
theorem case6SourceBlock33KeysPart0Item3 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock33RowsPart0 : case6RowsForBlock33Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock33Part0, List.all_cons, List.all_nil, case6SourceBlock33RowsPart0Item0, case6SourceBlock33RowsPart0Item1, case6SourceBlock33RowsPart0Item2, case6SourceBlock33RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock33KeysPart0 :
    case6RowsForBlock33Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock33KeysPart0Item0 (case6BoolAndTrue case6SourceBlock33KeysPart0Item1 (case6BoolAndTrue case6SourceBlock33KeysPart0Item2 (case6BoolAndTrue case6SourceBlock33KeysPart0Item3 rfl))))

theorem case6SourceBlock33Rows :
    case6RangeCheck case6ActualBlockRowsOK 33 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock33.all case6RowOk) = true
  exact case6SourceBlock33RowsPart0

theorem case6SourceBlock33Keys :
    case6RangeCheck case6ActualBlockKeysOK 33 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock33.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock33KeysPart0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock34Enum :
    case6RangeCheck case6RowBlockCheck 34 1 = true :=
  case6BoundedRows_check 34 (by decide +kernel)

private theorem case6SourceBlock34RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry59.2) && ((sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry61.2))) && (((sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 34) case6BEntry75.2)))) = true := by decide +kernel

theorem case6SourceBlock34RowsPart0Item0 : case6RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).1).1)
theorem case6SourceBlock34KeysPart0Item0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock34RowsPart0Item1 : case6RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock34KeysPart0Item1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock34RowsPart0Item2 : case6RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock34KeysPart0Item2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock34RowsPart0Item3 : case6RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock34KeysPart0Item3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock34RowsPart0 : case6RowsForBlock34Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock34Part0, List.all_cons, List.all_nil, case6SourceBlock34RowsPart0Item0, case6SourceBlock34RowsPart0Item1, case6SourceBlock34RowsPart0Item2, case6SourceBlock34RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock34KeysPart0 :
    case6RowsForBlock34Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock34KeysPart0Item0 (case6BoolAndTrue case6SourceBlock34KeysPart0Item1 (case6BoolAndTrue case6SourceBlock34KeysPart0Item2 (case6BoolAndTrue case6SourceBlock34KeysPart0Item3 rfl))))

theorem case6SourceBlock34RowsPart1Item0 : case6RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock34KeysPart1Item0 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock34RowsPart1Item1 : case6RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock34KeysPart1Item1 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock34RowsPart1Item2 : case6RowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock34RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock34KeysPart1Item2 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock34RowsPart1 : case6RowsForBlock34Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock34Part1, List.all_cons, List.all_nil, case6SourceBlock34RowsPart1Item0, case6SourceBlock34RowsPart1Item1, case6SourceBlock34RowsPart1Item2, Bool.true_and]

theorem case6SourceBlock34KeysPart1 :
    case6RowsForBlock34Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock34KeysPart1Item0 (case6BoolAndTrue case6SourceBlock34KeysPart1Item1 (case6BoolAndTrue case6SourceBlock34KeysPart1Item2 rfl)))

theorem case6SourceBlock34Rows :
    case6RangeCheck case6ActualBlockRowsOK 34 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock34.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock34RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock34RowsPart0 p hp

theorem case6SourceBlock34Keys :
    case6RangeCheck case6ActualBlockKeysOK 34 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock34.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock34KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock34KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock35Enum :
    case6RangeCheck case6RowBlockCheck 35 1 = true :=
  case6BoundedRows_check 35 (by decide +kernel)

private theorem case6SourceBlock35RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 35) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 35) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 35) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 35) case6BEntry10.2))) = true := by decide +kernel

theorem case6SourceBlock35RowsPart0Item0 : case6RowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock35RowsPart0Item0_batch).1).1)
theorem case6SourceBlock35KeysPart0Item0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock35RowsPart0Item1 : case6RowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock35RowsPart0Item0_batch).1).2)
theorem case6SourceBlock35KeysPart0Item1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock35RowsPart0Item2 : case6RowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock35RowsPart0Item0_batch).2).1)
theorem case6SourceBlock35KeysPart0Item2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock35RowsPart0Item3 : case6RowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock35RowsPart0Item0_batch).2).2)
theorem case6SourceBlock35KeysPart0Item3 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock35RowsPart0 : case6RowsForBlock35Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock35Part0, List.all_cons, List.all_nil, case6SourceBlock35RowsPart0Item0, case6SourceBlock35RowsPart0Item1, case6SourceBlock35RowsPart0Item2, case6SourceBlock35RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock35KeysPart0 :
    case6RowsForBlock35Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock35KeysPart0Item0 (case6BoolAndTrue case6SourceBlock35KeysPart0Item1 (case6BoolAndTrue case6SourceBlock35KeysPart0Item2 (case6BoolAndTrue case6SourceBlock35KeysPart0Item3 rfl))))

theorem case6SourceBlock35Rows :
    case6RangeCheck case6ActualBlockRowsOK 35 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock35.all case6RowOk) = true
  exact case6SourceBlock35RowsPart0

theorem case6SourceBlock35Keys :
    case6RangeCheck case6ActualBlockKeysOK 35 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock35.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  exact case6SourceBlock35KeysPart0

end Conjectures.Erdos.P931.FourThree
