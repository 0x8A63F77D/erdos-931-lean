module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock24Enum :
    case6RangeCheck case6RowBlockCheck 24 1 = true :=
  case6BoundedRows_check 24 (by decide +kernel)

private theorem case6SourceBlock24RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry62.2))) && (((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry64.2)) && ((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry66.2)))) = true := by decide +kernel

theorem case6SourceBlock24RowsPart0Item0 : case6RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock24KeysPart0Item0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock24RowsPart0Item1 : case6RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock24KeysPart0Item1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock24RowsPart0Item2 : case6RowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock24KeysPart0Item2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock24RowsPart0Item3 : case6RowOk ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock24KeysPart0Item3 : decide (((24,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock24RowsPart0 : case6RowsForBlock24Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock24Part0, List.all_cons, List.all_nil, case6SourceBlock24RowsPart0Item0, case6SourceBlock24RowsPart0Item1, case6SourceBlock24RowsPart0Item2, case6SourceBlock24RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock24KeysPart0 :
    case6RowsForBlock24Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock24KeysPart0Item0 (case6BoolAndTrue case6SourceBlock24KeysPart0Item1 (case6BoolAndTrue case6SourceBlock24KeysPart0Item2 (case6BoolAndTrue case6SourceBlock24KeysPart0Item3 rfl))))

theorem case6SourceBlock24RowsPart1Item0 : case6RowOk ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock24KeysPart1Item0 : decide (((24,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock24RowsPart1Item1 : case6RowOk ((24,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock24KeysPart1Item1 : decide (((24,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock24RowsPart1Item2 : case6RowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock24KeysPart1Item2 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock24RowsPart1Item3 : case6RowOk ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock24KeysPart1Item3 : decide (((24,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock24RowsPart1 : case6RowsForBlock24Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock24Part1, List.all_cons, List.all_nil, case6SourceBlock24RowsPart1Item0, case6SourceBlock24RowsPart1Item1, case6SourceBlock24RowsPart1Item2, case6SourceBlock24RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock24KeysPart1 :
    case6RowsForBlock24Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock24KeysPart1Item0 (case6BoolAndTrue case6SourceBlock24KeysPart1Item1 (case6BoolAndTrue case6SourceBlock24KeysPart1Item2 (case6BoolAndTrue case6SourceBlock24KeysPart1Item3 rfl))))

private theorem case6SourceBlock24RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry68.2)) && ((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry70.2))) && (((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry81.2)) && ((sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry82.2) && (sparseRow (case6LookupBlock case6BlockCache 24) case6BEntry83.2)))) = true := by decide +kernel

theorem case6SourceBlock24RowsPart2Item0 : case6RowOk ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock24KeysPart2Item0 : decide (((24,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock24RowsPart2Item1 : case6RowOk ((24,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock24KeysPart2Item1 : decide (((24,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock24RowsPart2Item2 : case6RowOk ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock24KeysPart2Item2 : decide (((24,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock24RowsPart2Item3 : case6RowOk ((24,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock24KeysPart2Item3 : decide (((24,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock24RowsPart2 : case6RowsForBlock24Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock24Part2, List.all_cons, List.all_nil, case6SourceBlock24RowsPart2Item0, case6SourceBlock24RowsPart2Item1, case6SourceBlock24RowsPart2Item2, case6SourceBlock24RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock24KeysPart2 :
    case6RowsForBlock24Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock24KeysPart2Item0 (case6BoolAndTrue case6SourceBlock24KeysPart2Item1 (case6BoolAndTrue case6SourceBlock24KeysPart2Item2 (case6BoolAndTrue case6SourceBlock24KeysPart2Item3 rfl))))

theorem case6SourceBlock24RowsPart3Item0 : case6RowOk ((24,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock24KeysPart3Item0 : decide (((24,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock24RowsPart3Item1 : case6RowOk ((24,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock24KeysPart3Item1 : decide (((24,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock24RowsPart3Item2 : case6RowOk ((24,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock24KeysPart3Item2 : decide (((24,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock24RowsPart3Item3 : case6RowOk ((24,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((24,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock24RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock24KeysPart3Item3 : decide (((24,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((24,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock24RowsPart3 : case6RowsForBlock24Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock24Part3, List.all_cons, List.all_nil, case6SourceBlock24RowsPart3Item0, case6SourceBlock24RowsPart3Item1, case6SourceBlock24RowsPart3Item2, case6SourceBlock24RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock24KeysPart3 :
    case6RowsForBlock24Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((24,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock24KeysPart3Item0 (case6BoolAndTrue case6SourceBlock24KeysPart3Item1 (case6BoolAndTrue case6SourceBlock24KeysPart3Item2 (case6BoolAndTrue case6SourceBlock24KeysPart3Item3 rfl))))

theorem case6SourceBlock24Rows :
    case6RangeCheck case6ActualBlockRowsOK 24 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock24.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock24RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock24RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock24RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock24RowsPart0 p hp

theorem case6SourceBlock24Keys :
    case6RangeCheck case6ActualBlockKeysOK 24 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock24.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock24KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock24KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock24KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock24KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock25Enum :
    case6RangeCheck case6RowBlockCheck 25 1 = true :=
  case6BoundedRows_check 25 (by decide +kernel)

private theorem case6SourceBlock25RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry10.2)) && ((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry12.2)))) = true := by decide +kernel

theorem case6SourceBlock25RowsPart0Item0 : case6RowOk ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock25KeysPart0Item0 : decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock25RowsPart0Item1 : case6RowOk ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock25KeysPart0Item1 : decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock25RowsPart0Item2 : case6RowOk ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock25KeysPart0Item2 : decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock25RowsPart0Item3 : case6RowOk ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock25KeysPart0Item3 : decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock25RowsPart0 : case6RowsForBlock25Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part0, List.all_cons, List.all_nil, case6SourceBlock25RowsPart0Item0, case6SourceBlock25RowsPart0Item1, case6SourceBlock25RowsPart0Item2, case6SourceBlock25RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart0 :
    case6RowsForBlock25Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart0Item0 (case6BoolAndTrue case6SourceBlock25KeysPart0Item1 (case6BoolAndTrue case6SourceBlock25KeysPart0Item2 (case6BoolAndTrue case6SourceBlock25KeysPart0Item3 rfl))))

theorem case6SourceBlock25RowsPart1Item0 : case6RowOk ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock25KeysPart1Item0 : decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock25RowsPart1Item1 : case6RowOk ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock25KeysPart1Item1 : decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock25RowsPart1Item2 : case6RowOk ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock25KeysPart1Item2 : decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock25RowsPart1Item3 : case6RowOk ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock25KeysPart1Item3 : decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock25RowsPart1 : case6RowsForBlock25Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part1, List.all_cons, List.all_nil, case6SourceBlock25RowsPart1Item0, case6SourceBlock25RowsPart1Item1, case6SourceBlock25RowsPart1Item2, case6SourceBlock25RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart1 :
    case6RowsForBlock25Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart1Item0 (case6BoolAndTrue case6SourceBlock25KeysPart1Item1 (case6BoolAndTrue case6SourceBlock25KeysPart1Item2 (case6BoolAndTrue case6SourceBlock25KeysPart1Item3 rfl))))

private theorem case6SourceBlock25RowsPart2Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry30.2)) && ((sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry31.2) && (sparseRow (case6LookupBlock case6BlockCache 25) case6BEntry59.2))) = true := by decide +kernel

theorem case6SourceBlock25RowsPart2Item0 : case6RowOk ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart2Item0_batch).1).1)
theorem case6SourceBlock25KeysPart2Item0 : decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock25RowsPart2Item1 : case6RowOk ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart2Item0_batch).1).2)
theorem case6SourceBlock25KeysPart2Item1 : decide (((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock25RowsPart2Item2 : case6RowOk ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart2Item0_batch).2).1)
theorem case6SourceBlock25KeysPart2Item2 : decide (((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock25RowsPart2Item3 : case6RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock25RowsPart2Item0_batch).2).2)
theorem case6SourceBlock25KeysPart2Item3 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock25RowsPart2 : case6RowsForBlock25Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock25Part2, List.all_cons, List.all_nil, case6SourceBlock25RowsPart2Item0, case6SourceBlock25RowsPart2Item1, case6SourceBlock25RowsPart2Item2, case6SourceBlock25RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock25KeysPart2 :
    case6RowsForBlock25Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock25KeysPart2Item0 (case6BoolAndTrue case6SourceBlock25KeysPart2Item1 (case6BoolAndTrue case6SourceBlock25KeysPart2Item2 (case6BoolAndTrue case6SourceBlock25KeysPart2Item3 rfl))))

theorem case6SourceBlock25Rows :
    case6RangeCheck case6ActualBlockRowsOK 25 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock25.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock25RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock25RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock25RowsPart0 p hp

theorem case6SourceBlock25Keys :
    case6RangeCheck case6ActualBlockKeysOK 25 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock25.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock25KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock25KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock25KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock26Enum :
    case6RangeCheck case6RowBlockCheck 26 1 = true :=
  case6BoundedRows_check 26 (by decide +kernel)

private theorem case6SourceBlock26RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry0.2) && ((sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry1.2) && (sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry2.2))) && ((sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry10.2) && ((sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 26) case6BEntry60.2)))) = true := by decide +kernel

theorem case6SourceBlock26RowsPart0Item0 : case6RowOk ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).1).1)
theorem case6SourceBlock26KeysPart0Item0 : decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock26RowsPart0Item1 : case6RowOk ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock26KeysPart0Item1 : decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock26RowsPart0Item2 : case6RowOk ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock26KeysPart0Item2 : decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock26RowsPart0Item3 : case6RowOk ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).2).1)
theorem case6SourceBlock26KeysPart0Item3 : decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock26RowsPart0 : case6RowsForBlock26Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock26Part0, List.all_cons, List.all_nil, case6SourceBlock26RowsPart0Item0, case6SourceBlock26RowsPart0Item1, case6SourceBlock26RowsPart0Item2, case6SourceBlock26RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock26KeysPart0 :
    case6RowsForBlock26Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock26KeysPart0Item0 (case6BoolAndTrue case6SourceBlock26KeysPart0Item1 (case6BoolAndTrue case6SourceBlock26KeysPart0Item2 (case6BoolAndTrue case6SourceBlock26KeysPart0Item3 rfl))))

theorem case6SourceBlock26RowsPart1Item0 : case6RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock26KeysPart1Item0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock26RowsPart1Item1 : case6RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock26RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock26KeysPart1Item1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock26RowsPart1 : case6RowsForBlock26Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock26Part1, List.all_cons, List.all_nil, case6SourceBlock26RowsPart1Item0, case6SourceBlock26RowsPart1Item1, Bool.true_and]

theorem case6SourceBlock26KeysPart1 :
    case6RowsForBlock26Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock26KeysPart1Item0 (case6BoolAndTrue case6SourceBlock26KeysPart1Item1 rfl))

theorem case6SourceBlock26Rows :
    case6RangeCheck case6ActualBlockRowsOK 26 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock26.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock26RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock26RowsPart0 p hp

theorem case6SourceBlock26Keys :
    case6RangeCheck case6ActualBlockKeysOK 26 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock26.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock26KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock26KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock27Enum :
    case6RangeCheck case6RowBlockCheck 27 1 = true :=
  case6BoundedRows_check 27 (by decide +kernel)

private theorem case6SourceBlock27RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 27) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 27) case6BEntry59.2)) && ((sparseRow (case6LookupBlock case6BlockCache 27) case6BEntry60.2) && ((sparseRow (case6LookupBlock case6BlockCache 27) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 27) case6BEntry65.2)))) = true := by decide +kernel

theorem case6SourceBlock27RowsPart0Item0 : case6RowOk ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock27RowsPart0Item0_batch).1).1)
theorem case6SourceBlock27KeysPart0Item0 : decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock27RowsPart0Item1 : case6RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock27RowsPart0Item0_batch).1).2)
theorem case6SourceBlock27KeysPart0Item1 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock27RowsPart0Item2 : case6RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock27RowsPart0Item0_batch).2).1)
theorem case6SourceBlock27KeysPart0Item2 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock27RowsPart0Item3 : case6RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock27RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock27KeysPart0Item3 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock27RowsPart0 : case6RowsForBlock27Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock27Part0, List.all_cons, List.all_nil, case6SourceBlock27RowsPart0Item0, case6SourceBlock27RowsPart0Item1, case6SourceBlock27RowsPart0Item2, case6SourceBlock27RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock27KeysPart0 :
    case6RowsForBlock27Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock27KeysPart0Item0 (case6BoolAndTrue case6SourceBlock27KeysPart0Item1 (case6BoolAndTrue case6SourceBlock27KeysPart0Item2 (case6BoolAndTrue case6SourceBlock27KeysPart0Item3 rfl))))

theorem case6SourceBlock27RowsPart1Item0 : case6RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock27RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock27KeysPart1Item0 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock27RowsPart1 : case6RowsForBlock27Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock27Part1, List.all_cons, List.all_nil, case6SourceBlock27RowsPart1Item0, Bool.true_and]

theorem case6SourceBlock27KeysPart1 :
    case6RowsForBlock27Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock27KeysPart1Item0 rfl)

theorem case6SourceBlock27Rows :
    case6RangeCheck case6ActualBlockRowsOK 27 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock27.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock27RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock27RowsPart0 p hp

theorem case6SourceBlock27Keys :
    case6RangeCheck case6ActualBlockKeysOK 27 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock27.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock27KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock27KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock28Enum :
    case6RangeCheck case6RowBlockCheck 28 1 = true :=
  case6BoundedRows_check 28 (by decide +kernel)

private theorem case6SourceBlock28RowsPart0Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry59.2) && ((sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry61.2))) && ((sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry62.2) && ((sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 28) case6BEntry66.2)))) = true := by decide +kernel

theorem case6SourceBlock28RowsPart0Item0 : case6RowOk ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).1).1)
theorem case6SourceBlock28KeysPart0Item0 : decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock28RowsPart0Item1 : case6RowOk ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock28KeysPart0Item1 : decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock28RowsPart0Item2 : case6RowOk ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock28KeysPart0Item2 : decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock28RowsPart0Item3 : case6RowOk ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).2).1)
theorem case6SourceBlock28KeysPart0Item3 : decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock28RowsPart0 : case6RowsForBlock28Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock28Part0, List.all_cons, List.all_nil, case6SourceBlock28RowsPart0Item0, case6SourceBlock28RowsPart0Item1, case6SourceBlock28RowsPart0Item2, case6SourceBlock28RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock28KeysPart0 :
    case6RowsForBlock28Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock28KeysPart0Item0 (case6BoolAndTrue case6SourceBlock28KeysPart0Item1 (case6BoolAndTrue case6SourceBlock28KeysPart0Item2 (case6BoolAndTrue case6SourceBlock28KeysPart0Item3 rfl))))

theorem case6SourceBlock28RowsPart1Item0 : case6RowOk ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock28KeysPart1Item0 : decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock28RowsPart1Item1 : case6RowOk ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock28RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock28KeysPart1Item1 : decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock28RowsPart1 : case6RowsForBlock28Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock28Part1, List.all_cons, List.all_nil, case6SourceBlock28RowsPart1Item0, case6SourceBlock28RowsPart1Item1, Bool.true_and]

theorem case6SourceBlock28KeysPart1 :
    case6RowsForBlock28Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock28KeysPart1Item0 (case6BoolAndTrue case6SourceBlock28KeysPart1Item1 rfl))

theorem case6SourceBlock28Rows :
    case6RangeCheck case6ActualBlockRowsOK 28 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock28.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock28RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock28RowsPart0 p hp

theorem case6SourceBlock28Keys :
    case6RangeCheck case6ActualBlockKeysOK 28 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock28.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock28KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock28KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock29Enum :
    case6RangeCheck case6RowBlockCheck 29 1 = true :=
  case6BoundedRows_check 29 (by decide +kernel)

private theorem case6SourceBlock29RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry62.2))) && (((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry67.2)))) = true := by decide +kernel

theorem case6SourceBlock29RowsPart0Item0 : case6RowOk ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock29KeysPart0Item0 : decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock29RowsPart0Item1 : case6RowOk ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock29KeysPart0Item1 : decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock29RowsPart0Item2 : case6RowOk ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock29KeysPart0Item2 : decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock29RowsPart0Item3 : case6RowOk ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock29KeysPart0Item3 : decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock29RowsPart0 : case6RowsForBlock29Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock29Part0, List.all_cons, List.all_nil, case6SourceBlock29RowsPart0Item0, case6SourceBlock29RowsPart0Item1, case6SourceBlock29RowsPart0Item2, case6SourceBlock29RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock29KeysPart0 :
    case6RowsForBlock29Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock29KeysPart0Item0 (case6BoolAndTrue case6SourceBlock29KeysPart0Item1 (case6BoolAndTrue case6SourceBlock29KeysPart0Item2 (case6BoolAndTrue case6SourceBlock29KeysPart0Item3 rfl))))

theorem case6SourceBlock29RowsPart1Item0 : case6RowOk ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock29KeysPart1Item0 : decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock29RowsPart1Item1 : case6RowOk ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock29KeysPart1Item1 : decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock29RowsPart1Item2 : case6RowOk ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock29KeysPart1Item2 : decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock29RowsPart1Item3 : case6RowOk ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock29KeysPart1Item3 : decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock29RowsPart1 : case6RowsForBlock29Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock29Part1, List.all_cons, List.all_nil, case6SourceBlock29RowsPart1Item0, case6SourceBlock29RowsPart1Item1, case6SourceBlock29RowsPart1Item2, case6SourceBlock29RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock29KeysPart1 :
    case6RowsForBlock29Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock29KeysPart1Item0 (case6BoolAndTrue case6SourceBlock29KeysPart1Item1 (case6BoolAndTrue case6SourceBlock29KeysPart1Item2 (case6BoolAndTrue case6SourceBlock29KeysPart1Item3 rfl))))

private theorem case6SourceBlock29RowsPart2Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry69.2) && ((sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 29) case6BEntry81.2))) = true := by decide +kernel

theorem case6SourceBlock29RowsPart2Item0 : case6RowOk ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock29RowsPart2Item0_batch).1)
theorem case6SourceBlock29KeysPart2Item0 : decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock29RowsPart2Item1 : case6RowOk ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart2Item0_batch).2).1)
theorem case6SourceBlock29KeysPart2Item1 : decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock29RowsPart2Item2 : case6RowOk ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock29RowsPart2Item0_batch).2).2)
theorem case6SourceBlock29KeysPart2Item2 : decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock29RowsPart2 : case6RowsForBlock29Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock29Part2, List.all_cons, List.all_nil, case6SourceBlock29RowsPart2Item0, case6SourceBlock29RowsPart2Item1, case6SourceBlock29RowsPart2Item2, Bool.true_and]

theorem case6SourceBlock29KeysPart2 :
    case6RowsForBlock29Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock29KeysPart2Item0 (case6BoolAndTrue case6SourceBlock29KeysPart2Item1 (case6BoolAndTrue case6SourceBlock29KeysPart2Item2 rfl)))

theorem case6SourceBlock29Rows :
    case6RangeCheck case6ActualBlockRowsOK 29 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock29.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock29RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock29RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock29RowsPart0 p hp

theorem case6SourceBlock29Keys :
    case6RangeCheck case6ActualBlockKeysOK 29 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock29.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock29KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock29KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock29KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
