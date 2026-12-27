module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock18Enum :
    case6RangeCheck case6RowBlockCheck 18 1 = true :=
  case6BoundedRows_check 18 (by decide +kernel)

private theorem case6SourceBlock18RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry59.2)) && ((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry61.2))) && (((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry63.2)) && ((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry64.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry65.2)))) = true := by decide +kernel

theorem case6SourceBlock18RowsPart0Item0 : case6RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock18KeysPart0Item0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock18RowsPart0Item1 : case6RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock18KeysPart0Item1 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock18RowsPart0Item2 : case6RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock18KeysPart0Item2 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock18RowsPart0Item3 : case6RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock18KeysPart0Item3 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock18RowsPart0 : case6RowsForBlock18Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part0, List.all_cons, List.all_nil, case6SourceBlock18RowsPart0Item0, case6SourceBlock18RowsPart0Item1, case6SourceBlock18RowsPart0Item2, case6SourceBlock18RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart0 :
    case6RowsForBlock18Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart0Item0 (case6BoolAndTrue case6SourceBlock18KeysPart0Item1 (case6BoolAndTrue case6SourceBlock18KeysPart0Item2 (case6BoolAndTrue case6SourceBlock18KeysPart0Item3 rfl))))

theorem case6SourceBlock18RowsPart1Item0 : case6RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock18KeysPart1Item0 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock18RowsPart1Item1 : case6RowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock18KeysPart1Item1 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock18RowsPart1Item2 : case6RowOk ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock18KeysPart1Item2 : decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock18RowsPart1Item3 : case6RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock18KeysPart1Item3 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock18RowsPart1 : case6RowsForBlock18Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part1, List.all_cons, List.all_nil, case6SourceBlock18RowsPart1Item0, case6SourceBlock18RowsPart1Item1, case6SourceBlock18RowsPart1Item2, case6SourceBlock18RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart1 :
    case6RowsForBlock18Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart1Item0 (case6BoolAndTrue case6SourceBlock18KeysPart1Item1 (case6BoolAndTrue case6SourceBlock18KeysPart1Item2 (case6BoolAndTrue case6SourceBlock18KeysPart1Item3 rfl))))

private theorem case6SourceBlock18RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry66.2) && ((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry68.2))) && (((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry70.2)) && ((sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 18) case6BEntry81.2)))) = true := by decide +kernel

theorem case6SourceBlock18RowsPart2Item0 : case6RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).1).1)
theorem case6SourceBlock18KeysPart2Item0 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock18RowsPart2Item1 : case6RowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock18KeysPart2Item1 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock18RowsPart2Item2 : case6RowOk ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock18KeysPart2Item2 : decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock18RowsPart2Item3 : case6RowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock18KeysPart2Item3 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock18RowsPart2 : case6RowsForBlock18Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part2, List.all_cons, List.all_nil, case6SourceBlock18RowsPart2Item0, case6SourceBlock18RowsPart2Item1, case6SourceBlock18RowsPart2Item2, case6SourceBlock18RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock18KeysPart2 :
    case6RowsForBlock18Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart2Item0 (case6BoolAndTrue case6SourceBlock18KeysPart2Item1 (case6BoolAndTrue case6SourceBlock18KeysPart2Item2 (case6BoolAndTrue case6SourceBlock18KeysPart2Item3 rfl))))

theorem case6SourceBlock18RowsPart3Item0 : case6RowOk ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock18KeysPart3Item0 : decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock18RowsPart3Item1 : case6RowOk ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock18KeysPart3Item1 : decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock18RowsPart3Item2 : case6RowOk ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock18RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock18KeysPart3Item2 : decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock18RowsPart3 : case6RowsForBlock18Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock18Part3, List.all_cons, List.all_nil, case6SourceBlock18RowsPart3Item0, case6SourceBlock18RowsPart3Item1, case6SourceBlock18RowsPart3Item2, Bool.true_and]

theorem case6SourceBlock18KeysPart3 :
    case6RowsForBlock18Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock18KeysPart3Item0 (case6BoolAndTrue case6SourceBlock18KeysPart3Item1 (case6BoolAndTrue case6SourceBlock18KeysPart3Item2 rfl)))

theorem case6SourceBlock18Rows :
    case6RangeCheck case6ActualBlockRowsOK 18 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock18.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock18RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock18RowsPart0 p hp

theorem case6SourceBlock18Keys :
    case6RangeCheck case6ActualBlockKeysOK 18 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock18.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock18KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock18KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock19Enum :
    case6RangeCheck case6RowBlockCheck 19 1 = true :=
  case6BoundedRows_check 19 (by decide +kernel)

private theorem case6SourceBlock19RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry62.2))) && (((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry64.2)) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry65.2)))) = true := by decide +kernel

theorem case6SourceBlock19RowsPart0Item0 : case6RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock19KeysPart0Item0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock19RowsPart0Item1 : case6RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock19KeysPart0Item1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock19RowsPart0Item2 : case6RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock19KeysPart0Item2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock19RowsPart0Item3 : case6RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock19KeysPart0Item3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock19RowsPart0 : case6RowsForBlock19Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part0, List.all_cons, List.all_nil, case6SourceBlock19RowsPart0Item0, case6SourceBlock19RowsPart0Item1, case6SourceBlock19RowsPart0Item2, case6SourceBlock19RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock19KeysPart0 :
    case6RowsForBlock19Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart0Item0 (case6BoolAndTrue case6SourceBlock19KeysPart0Item1 (case6BoolAndTrue case6SourceBlock19KeysPart0Item2 (case6BoolAndTrue case6SourceBlock19KeysPart0Item3 rfl))))

theorem case6SourceBlock19RowsPart1Item0 : case6RowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock19KeysPart1Item0 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock19RowsPart1Item1 : case6RowOk ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock19KeysPart1Item1 : decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock19RowsPart1Item2 : case6RowOk ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock19KeysPart1Item2 : decide (((19,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock19RowsPart1Item3 : case6RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock19KeysPart1Item3 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock19RowsPart1 : case6RowsForBlock19Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part1, List.all_cons, List.all_nil, case6SourceBlock19RowsPart1Item0, case6SourceBlock19RowsPart1Item1, case6SourceBlock19RowsPart1Item2, case6SourceBlock19RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock19KeysPart1 :
    case6RowsForBlock19Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart1Item0 (case6BoolAndTrue case6SourceBlock19KeysPart1Item1 (case6BoolAndTrue case6SourceBlock19KeysPart1Item2 (case6BoolAndTrue case6SourceBlock19KeysPart1Item3 rfl))))

private theorem case6SourceBlock19RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry67.2)) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry68.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry72.2))) && (((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry70.2)) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry74.2)))) = true := by decide +kernel

theorem case6SourceBlock19RowsPart2Item0 : case6RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock19KeysPart2Item0 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock19RowsPart2Item1 : case6RowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock19KeysPart2Item1 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock19RowsPart2Item2 : case6RowOk ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock19KeysPart2Item2 : decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock19RowsPart2Item3 : case6RowOk ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock19KeysPart2Item3 : decide (((19,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock19RowsPart2 : case6RowsForBlock19Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part2, List.all_cons, List.all_nil, case6SourceBlock19RowsPart2Item0, case6SourceBlock19RowsPart2Item1, case6SourceBlock19RowsPart2Item2, case6SourceBlock19RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock19KeysPart2 :
    case6RowsForBlock19Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart2Item0 (case6BoolAndTrue case6SourceBlock19KeysPart2Item1 (case6BoolAndTrue case6SourceBlock19KeysPart2Item2 (case6BoolAndTrue case6SourceBlock19KeysPart2Item3 rfl))))

theorem case6SourceBlock19RowsPart3Item0 : case6RowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock19KeysPart3Item0 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock19RowsPart3Item1 : case6RowOk ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock19KeysPart3Item1 : decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock19RowsPart3Item2 : case6RowOk ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock19KeysPart3Item2 : decide (((19,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock19RowsPart3Item3 : case6RowOk ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock19KeysPart3Item3 : decide (((19,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock19RowsPart3 : case6RowsForBlock19Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part3, List.all_cons, List.all_nil, case6SourceBlock19RowsPart3Item0, case6SourceBlock19RowsPart3Item1, case6SourceBlock19RowsPart3Item2, case6SourceBlock19RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock19KeysPart3 :
    case6RowsForBlock19Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart3Item0 (case6BoolAndTrue case6SourceBlock19KeysPart3Item1 (case6BoolAndTrue case6SourceBlock19KeysPart3Item2 (case6BoolAndTrue case6SourceBlock19KeysPart3Item3 rfl))))

private theorem case6SourceBlock19RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry75.2) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry81.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry82.2))) && (((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry90.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry83.2)) && ((sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry92.2) && (sparseRow (case6LookupBlock case6BlockCache 19) case6BEntry95.2)))) = true := by decide +kernel

theorem case6SourceBlock19RowsPart4Item0 : case6RowOk ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).1).1)
theorem case6SourceBlock19KeysPart4Item0 : decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock19RowsPart4Item1 : case6RowOk ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock19KeysPart4Item1 : decide (((19,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock19RowsPart4Item2 : case6RowOk ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock19KeysPart4Item2 : decide (((19,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock19RowsPart4Item3 : case6RowOk ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock19KeysPart4Item3 : decide (((19,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock19RowsPart4 : case6RowsForBlock19Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part4, List.all_cons, List.all_nil, case6SourceBlock19RowsPart4Item0, case6SourceBlock19RowsPart4Item1, case6SourceBlock19RowsPart4Item2, case6SourceBlock19RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock19KeysPart4 :
    case6RowsForBlock19Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart4Item0 (case6BoolAndTrue case6SourceBlock19KeysPart4Item1 (case6BoolAndTrue case6SourceBlock19KeysPart4Item2 (case6BoolAndTrue case6SourceBlock19KeysPart4Item3 rfl))))

theorem case6SourceBlock19RowsPart5Item0 : case6RowOk ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock19KeysPart5Item0 : decide (((19,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock19RowsPart5Item1 : case6RowOk ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock19KeysPart5Item1 : decide (((19,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock19RowsPart5Item2 : case6RowOk ((19,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((19,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock19RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock19KeysPart5Item2 : decide (((19,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((19,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock19RowsPart5 : case6RowsForBlock19Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock19Part5, List.all_cons, List.all_nil, case6SourceBlock19RowsPart5Item0, case6SourceBlock19RowsPart5Item1, case6SourceBlock19RowsPart5Item2, Bool.true_and]

theorem case6SourceBlock19KeysPart5 :
    case6RowsForBlock19Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((19,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock19KeysPart5Item0 (case6BoolAndTrue case6SourceBlock19KeysPart5Item1 (case6BoolAndTrue case6SourceBlock19KeysPart5Item2 rfl)))

theorem case6SourceBlock19Rows :
    case6RangeCheck case6ActualBlockRowsOK 19 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock19.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock19RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock19RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock19RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock19RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock19RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock19RowsPart0 p hp

theorem case6SourceBlock19Keys :
    case6RangeCheck case6ActualBlockKeysOK 19 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock19.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock19KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock19KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock19KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock19KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock19KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock19KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock20Enum :
    case6RangeCheck case6RowBlockCheck 20 1 = true :=
  case6BoundedRows_check 20 (by decide +kernel)

private theorem case6SourceBlock20RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry11.2)))) = true := by decide +kernel

theorem case6SourceBlock20RowsPart0Item0 : case6RowOk ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock20KeysPart0Item0 : decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock20RowsPart0Item1 : case6RowOk ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock20KeysPart0Item1 : decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock20RowsPart0Item2 : case6RowOk ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock20KeysPart0Item2 : decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock20RowsPart0Item3 : case6RowOk ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock20KeysPart0Item3 : decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock20RowsPart0 : case6RowsForBlock20Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock20Part0, List.all_cons, List.all_nil, case6SourceBlock20RowsPart0Item0, case6SourceBlock20RowsPart0Item1, case6SourceBlock20RowsPart0Item2, case6SourceBlock20RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock20KeysPart0 :
    case6RowsForBlock20Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock20KeysPart0Item0 (case6BoolAndTrue case6SourceBlock20KeysPart0Item1 (case6BoolAndTrue case6SourceBlock20KeysPart0Item2 (case6BoolAndTrue case6SourceBlock20KeysPart0Item3 rfl))))

theorem case6SourceBlock20RowsPart1Item0 : case6RowOk ((20,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock20KeysPart1Item0 : decide (((20,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock20RowsPart1Item1 : case6RowOk ((20,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock20KeysPart1Item1 : decide (((20,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock20RowsPart1Item2 : case6RowOk ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock20KeysPart1Item2 : decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock20RowsPart1Item3 : case6RowOk ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock20KeysPart1Item3 : decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock20RowsPart1 : case6RowsForBlock20Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock20Part1, List.all_cons, List.all_nil, case6SourceBlock20RowsPart1Item0, case6SourceBlock20RowsPart1Item1, case6SourceBlock20RowsPart1Item2, case6SourceBlock20RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock20KeysPart1 :
    case6RowsForBlock20Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock20KeysPart1Item0 (case6BoolAndTrue case6SourceBlock20KeysPart1Item1 (case6BoolAndTrue case6SourceBlock20KeysPart1Item2 (case6BoolAndTrue case6SourceBlock20KeysPart1Item3 rfl))))

private theorem case6SourceBlock20RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry13.2)) && ((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry19.2))) && (((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry31.2)) && ((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry32.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry37.2)))) = true := by decide +kernel

theorem case6SourceBlock20RowsPart2Item0 : case6RowOk ((20,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock20KeysPart2Item0 : decide (((20,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock20RowsPart2Item1 : case6RowOk ((20,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock20KeysPart2Item1 : decide (((20,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock20RowsPart2Item2 : case6RowOk ((20,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock20KeysPart2Item2 : decide (((20,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock20RowsPart2Item3 : case6RowOk ((20,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock20KeysPart2Item3 : decide (((20,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock20RowsPart2 : case6RowsForBlock20Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock20Part2, List.all_cons, List.all_nil, case6SourceBlock20RowsPart2Item0, case6SourceBlock20RowsPart2Item1, case6SourceBlock20RowsPart2Item2, case6SourceBlock20RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock20KeysPart2 :
    case6RowsForBlock20Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock20KeysPart2Item0 (case6BoolAndTrue case6SourceBlock20KeysPart2Item1 (case6BoolAndTrue case6SourceBlock20KeysPart2Item2 (case6BoolAndTrue case6SourceBlock20KeysPart2Item3 rfl))))

theorem case6SourceBlock20RowsPart3Item0 : case6RowOk ((20,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock20KeysPart3Item0 : decide (((20,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock20RowsPart3Item1 : case6RowOk ((20,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock20KeysPart3Item1 : decide (((20,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock20RowsPart3Item2 : case6RowOk ((20,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock20KeysPart3Item2 : decide (((20,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock20RowsPart3Item3 : case6RowOk ((20,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock20RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock20KeysPart3Item3 : decide (((20,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock20RowsPart3 : case6RowsForBlock20Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock20Part3, List.all_cons, List.all_nil, case6SourceBlock20RowsPart3Item0, case6SourceBlock20RowsPart3Item1, case6SourceBlock20RowsPart3Item2, case6SourceBlock20RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock20KeysPart3 :
    case6RowsForBlock20Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock20KeysPart3Item0 (case6BoolAndTrue case6SourceBlock20KeysPart3Item1 (case6BoolAndTrue case6SourceBlock20KeysPart3Item2 (case6BoolAndTrue case6SourceBlock20KeysPart3Item3 rfl))))

private theorem case6SourceBlock20RowsPart4Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 20) case6BEntry60.2)) = true := by decide +kernel

theorem case6SourceBlock20RowsPart4Item0 : case6RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock20RowsPart4Item0_batch).1)
theorem case6SourceBlock20KeysPart4Item0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock20RowsPart4Item1 : case6RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock20RowsPart4Item0_batch).2)
theorem case6SourceBlock20KeysPart4Item1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock20RowsPart4 : case6RowsForBlock20Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock20Part4, List.all_cons, List.all_nil, case6SourceBlock20RowsPart4Item0, case6SourceBlock20RowsPart4Item1, Bool.true_and]

theorem case6SourceBlock20KeysPart4 :
    case6RowsForBlock20Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock20KeysPart4Item0 (case6BoolAndTrue case6SourceBlock20KeysPart4Item1 rfl))

theorem case6SourceBlock20Rows :
    case6RangeCheck case6ActualBlockRowsOK 20 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock20.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock20RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock20RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock20RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock20RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock20RowsPart0 p hp

theorem case6SourceBlock20Keys :
    case6RangeCheck case6ActualBlockKeysOK 20 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock20.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock20KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock20KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock20KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock20KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock20KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock21Enum :
    case6RangeCheck case6RowBlockCheck 21 1 = true :=
  case6BoundedRows_check 21 (by decide +kernel)

private theorem case6SourceBlock21RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry11.2)) && ((sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry60.2)))) = true := by decide +kernel

theorem case6SourceBlock21RowsPart0Item0 : case6RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock21KeysPart0Item0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock21RowsPart0Item1 : case6RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock21KeysPart0Item1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock21RowsPart0Item2 : case6RowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock21KeysPart0Item2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock21RowsPart0Item3 : case6RowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock21KeysPart0Item3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock21RowsPart0 : case6RowsForBlock21Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock21Part0, List.all_cons, List.all_nil, case6SourceBlock21RowsPart0Item0, case6SourceBlock21RowsPart0Item1, case6SourceBlock21RowsPart0Item2, case6SourceBlock21RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock21KeysPart0 :
    case6RowsForBlock21Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock21KeysPart0Item0 (case6BoolAndTrue case6SourceBlock21KeysPart0Item1 (case6BoolAndTrue case6SourceBlock21KeysPart0Item2 (case6BoolAndTrue case6SourceBlock21KeysPart0Item3 rfl))))

theorem case6SourceBlock21RowsPart1Item0 : case6RowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock21KeysPart1Item0 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock21RowsPart1Item1 : case6RowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock21KeysPart1Item1 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock21RowsPart1Item2 : case6RowOk ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock21KeysPart1Item2 : decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock21RowsPart1Item3 : case6RowOk ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock21RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock21KeysPart1Item3 : decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock21RowsPart1 : case6RowsForBlock21Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock21Part1, List.all_cons, List.all_nil, case6SourceBlock21RowsPart1Item0, case6SourceBlock21RowsPart1Item1, case6SourceBlock21RowsPart1Item2, case6SourceBlock21RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock21KeysPart1 :
    case6RowsForBlock21Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock21KeysPart1Item0 (case6BoolAndTrue case6SourceBlock21KeysPart1Item1 (case6BoolAndTrue case6SourceBlock21KeysPart1Item2 (case6BoolAndTrue case6SourceBlock21KeysPart1Item3 rfl))))

private theorem case6SourceBlock21RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 21) case6BEntry65.2)) = true := by decide +kernel

theorem case6SourceBlock21RowsPart2Item0 : case6RowOk ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock21RowsPart2Item0_batch).1)
theorem case6SourceBlock21KeysPart2Item0 : decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock21RowsPart2Item1 : case6RowOk ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock21RowsPart2Item0_batch).2)
theorem case6SourceBlock21KeysPart2Item1 : decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock21RowsPart2 : case6RowsForBlock21Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock21Part2, List.all_cons, List.all_nil, case6SourceBlock21RowsPart2Item0, case6SourceBlock21RowsPart2Item1, Bool.true_and]

theorem case6SourceBlock21KeysPart2 :
    case6RowsForBlock21Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock21KeysPart2Item0 (case6BoolAndTrue case6SourceBlock21KeysPart2Item1 rfl))

theorem case6SourceBlock21Rows :
    case6RangeCheck case6ActualBlockRowsOK 21 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock21.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock21RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock21RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock21RowsPart0 p hp

theorem case6SourceBlock21Keys :
    case6RangeCheck case6ActualBlockKeysOK 21 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock21.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock21KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock21KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock21KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock22Enum :
    case6RangeCheck case6RowBlockCheck 22 1 = true :=
  case6BoundedRows_check 22 (by decide +kernel)

private theorem case6SourceBlock22RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 22) case6BEntry66.2)))) = true := by decide +kernel

theorem case6SourceBlock22RowsPart0Item0 : case6RowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock22KeysPart0Item0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock22RowsPart0Item1 : case6RowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock22KeysPart0Item1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock22RowsPart0Item2 : case6RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock22KeysPart0Item2 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock22RowsPart0Item3 : case6RowOk ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock22KeysPart0Item3 : decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock22RowsPart0 : case6RowsForBlock22Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock22Part0, List.all_cons, List.all_nil, case6SourceBlock22RowsPart0Item0, case6SourceBlock22RowsPart0Item1, case6SourceBlock22RowsPart0Item2, case6SourceBlock22RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock22KeysPart0 :
    case6RowsForBlock22Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock22KeysPart0Item0 (case6BoolAndTrue case6SourceBlock22KeysPart0Item1 (case6BoolAndTrue case6SourceBlock22KeysPart0Item2 (case6BoolAndTrue case6SourceBlock22KeysPart0Item3 rfl))))

theorem case6SourceBlock22RowsPart1Item0 : case6RowOk ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock22KeysPart1Item0 : decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock22RowsPart1Item1 : case6RowOk ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock22KeysPart1Item1 : decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock22RowsPart1Item2 : case6RowOk ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock22KeysPart1Item2 : decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock22RowsPart1Item3 : case6RowOk ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock22RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock22KeysPart1Item3 : decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock22RowsPart1 : case6RowsForBlock22Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock22Part1, List.all_cons, List.all_nil, case6SourceBlock22RowsPart1Item0, case6SourceBlock22RowsPart1Item1, case6SourceBlock22RowsPart1Item2, case6SourceBlock22RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock22KeysPart1 :
    case6RowsForBlock22Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock22KeysPart1Item0 (case6BoolAndTrue case6SourceBlock22KeysPart1Item1 (case6BoolAndTrue case6SourceBlock22KeysPart1Item2 (case6BoolAndTrue case6SourceBlock22KeysPart1Item3 rfl))))

theorem case6SourceBlock22Rows :
    case6RangeCheck case6ActualBlockRowsOK 22 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock22.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock22RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock22RowsPart0 p hp

theorem case6SourceBlock22Keys :
    case6RangeCheck case6ActualBlockKeysOK 22 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock22.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock22KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock22KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock23Enum :
    case6RangeCheck case6RowBlockCheck 23 1 = true :=
  case6BoundedRows_check 23 (by decide +kernel)

private theorem case6SourceBlock23RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry62.2))) && (((sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry67.2)))) = true := by decide +kernel

theorem case6SourceBlock23RowsPart0Item0 : case6RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock23KeysPart0Item0 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock23RowsPart0Item1 : case6RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock23KeysPart0Item1 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock23RowsPart0Item2 : case6RowOk ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock23KeysPart0Item2 : decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock23RowsPart0Item3 : case6RowOk ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock23KeysPart0Item3 : decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock23RowsPart0 : case6RowsForBlock23Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock23Part0, List.all_cons, List.all_nil, case6SourceBlock23RowsPart0Item0, case6SourceBlock23RowsPart0Item1, case6SourceBlock23RowsPart0Item2, case6SourceBlock23RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock23KeysPart0 :
    case6RowsForBlock23Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock23KeysPart0Item0 (case6BoolAndTrue case6SourceBlock23KeysPart0Item1 (case6BoolAndTrue case6SourceBlock23KeysPart0Item2 (case6BoolAndTrue case6SourceBlock23KeysPart0Item3 rfl))))

theorem case6SourceBlock23RowsPart1Item0 : case6RowOk ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock23KeysPart1Item0 : decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock23RowsPart1Item1 : case6RowOk ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock23KeysPart1Item1 : decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock23RowsPart1Item2 : case6RowOk ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock23KeysPart1Item2 : decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock23RowsPart1Item3 : case6RowOk ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock23RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock23KeysPart1Item3 : decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock23RowsPart1 : case6RowsForBlock23Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock23Part1, List.all_cons, List.all_nil, case6SourceBlock23RowsPart1Item0, case6SourceBlock23RowsPart1Item1, case6SourceBlock23RowsPart1Item2, case6SourceBlock23RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock23KeysPart1 :
    case6RowsForBlock23Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock23KeysPart1Item0 (case6BoolAndTrue case6SourceBlock23KeysPart1Item1 (case6BoolAndTrue case6SourceBlock23KeysPart1Item2 (case6BoolAndTrue case6SourceBlock23KeysPart1Item3 rfl))))

private theorem case6SourceBlock23RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 23) case6BEntry75.2)) = true := by decide +kernel

theorem case6SourceBlock23RowsPart2Item0 : case6RowOk ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock23RowsPart2Item0_batch).1)
theorem case6SourceBlock23KeysPart2Item0 : decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock23RowsPart2Item1 : case6RowOk ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock23RowsPart2Item0_batch).2)
theorem case6SourceBlock23KeysPart2Item1 : decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock23RowsPart2 : case6RowsForBlock23Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock23Part2, List.all_cons, List.all_nil, case6SourceBlock23RowsPart2Item0, case6SourceBlock23RowsPart2Item1, Bool.true_and]

theorem case6SourceBlock23KeysPart2 :
    case6RowsForBlock23Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock23KeysPart2Item0 (case6BoolAndTrue case6SourceBlock23KeysPart2Item1 rfl))

theorem case6SourceBlock23Rows :
    case6RangeCheck case6ActualBlockRowsOK 23 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock23.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock23RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock23RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock23RowsPart0 p hp

theorem case6SourceBlock23Keys :
    case6RangeCheck case6ActualBlockKeysOK 23 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock23.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock23KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock23KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock23KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
