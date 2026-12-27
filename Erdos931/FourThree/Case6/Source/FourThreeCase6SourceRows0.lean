module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock0Enum :
    case6RangeCheck case6RowBlockCheck 0 1 = true :=
  case6BoundedRows_check 0 (by decide +kernel)

private theorem case6SourceBlock0RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry7.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart0Item0 : case6RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart0Item0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock0RowsPart0Item1 : case6RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart0Item1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock0RowsPart0Item2 : case6RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart0Item2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock0RowsPart0Item3 : case6RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart0Item3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock0RowsPart0 : case6RowsForBlock0Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part0, List.all_cons, List.all_nil, case6SourceBlock0RowsPart0Item0, case6SourceBlock0RowsPart0Item1, case6SourceBlock0RowsPart0Item2, case6SourceBlock0RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart0 :
    case6RowsForBlock0Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart0Item0 (case6BoolAndTrue case6SourceBlock0KeysPart0Item1 (case6BoolAndTrue case6SourceBlock0KeysPart0Item2 (case6BoolAndTrue case6SourceBlock0KeysPart0Item3 rfl))))

theorem case6SourceBlock0RowsPart1Item0 : case6RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart1Item0 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock0RowsPart1Item1 : case6RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart1Item1 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock0RowsPart1Item2 : case6RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart1Item2 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock0RowsPart1Item3 : case6RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart1Item3 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock0RowsPart1 : case6RowsForBlock0Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part1, List.all_cons, List.all_nil, case6SourceBlock0RowsPart1Item0, case6SourceBlock0RowsPart1Item1, case6SourceBlock0RowsPart1Item2, case6SourceBlock0RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart1 :
    case6RowsForBlock0Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart1Item0 (case6BoolAndTrue case6SourceBlock0KeysPart1Item1 (case6BoolAndTrue case6SourceBlock0KeysPart1Item2 (case6BoolAndTrue case6SourceBlock0KeysPart1Item3 rfl))))

private theorem case6SourceBlock0RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry8.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry9.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry11.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry13.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry14.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry15.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart2Item0 : case6RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart2Item0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8 (by decide))

theorem case6SourceBlock0RowsPart2Item1 : case6RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry9 case6BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart2Item1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry9 case6BEntryMem9 (by decide))

theorem case6SourceBlock0RowsPart2Item2 : case6RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart2Item2 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock0RowsPart2Item3 : case6RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart2Item3 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock0RowsPart2 : case6RowsForBlock0Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part2, List.all_cons, List.all_nil, case6SourceBlock0RowsPart2Item0, case6SourceBlock0RowsPart2Item1, case6SourceBlock0RowsPart2Item2, case6SourceBlock0RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart2 :
    case6RowsForBlock0Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart2Item0 (case6BoolAndTrue case6SourceBlock0KeysPart2Item1 (case6BoolAndTrue case6SourceBlock0KeysPart2Item2 (case6BoolAndTrue case6SourceBlock0KeysPart2Item3 rfl))))

theorem case6SourceBlock0RowsPart3Item0 : case6RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart3Item0 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock0RowsPart3Item1 : case6RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart3Item1 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock0RowsPart3Item2 : case6RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart3Item2 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock0RowsPart3Item3 : case6RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart3Item3 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock0RowsPart3 : case6RowsForBlock0Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part3, List.all_cons, List.all_nil, case6SourceBlock0RowsPart3Item0, case6SourceBlock0RowsPart3Item1, case6SourceBlock0RowsPart3Item2, case6SourceBlock0RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart3 :
    case6RowsForBlock0Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart3Item0 (case6BoolAndTrue case6SourceBlock0KeysPart3Item1 (case6BoolAndTrue case6SourceBlock0KeysPart3Item2 (case6BoolAndTrue case6SourceBlock0KeysPart3Item3 rfl))))

private theorem case6SourceBlock0RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry16.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry17.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry19.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry21.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry22.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry23.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart4Item0 : case6RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart4Item0 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16 (by decide))

theorem case6SourceBlock0RowsPart4Item1 : case6RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry17 case6BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart4Item1 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry17 case6BEntryMem17 (by decide))

theorem case6SourceBlock0RowsPart4Item2 : case6RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart4Item2 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock0RowsPart4Item3 : case6RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart4Item3 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock0RowsPart4 : case6RowsForBlock0Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part4, List.all_cons, List.all_nil, case6SourceBlock0RowsPart4Item0, case6SourceBlock0RowsPart4Item1, case6SourceBlock0RowsPart4Item2, case6SourceBlock0RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart4 :
    case6RowsForBlock0Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart4Item0 (case6BoolAndTrue case6SourceBlock0KeysPart4Item1 (case6BoolAndTrue case6SourceBlock0KeysPart4Item2 (case6BoolAndTrue case6SourceBlock0KeysPart4Item3 rfl))))

theorem case6SourceBlock0RowsPart5Item0 : case6RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart5Item0 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock0RowsPart5Item1 : case6RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart5Item1 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock0RowsPart5Item2 : case6RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart5Item2 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22 (by decide))

theorem case6SourceBlock0RowsPart5Item3 : case6RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry23 case6BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart5Item3 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry23 case6BEntryMem23 (by decide))

theorem case6SourceBlock0RowsPart5 : case6RowsForBlock0Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part5, List.all_cons, List.all_nil, case6SourceBlock0RowsPart5Item0, case6SourceBlock0RowsPart5Item1, case6SourceBlock0RowsPart5Item2, case6SourceBlock0RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart5 :
    case6RowsForBlock0Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart5Item0 (case6BoolAndTrue case6SourceBlock0KeysPart5Item1 (case6BoolAndTrue case6SourceBlock0KeysPart5Item2 (case6BoolAndTrue case6SourceBlock0KeysPart5Item3 rfl))))

private theorem case6SourceBlock0RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry24.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry25.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry26.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry27.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry28.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry29.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry31.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart6Item0 : case6RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart6Item0 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock0RowsPart6Item1 : case6RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart6Item1 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock0RowsPart6Item2 : case6RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart6Item2 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26 (by decide))

theorem case6SourceBlock0RowsPart6Item3 : case6RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry27 case6BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart6Item3 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry27 case6BEntryMem27 (by decide))

theorem case6SourceBlock0RowsPart6 : case6RowsForBlock0Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part6, List.all_cons, List.all_nil, case6SourceBlock0RowsPart6Item0, case6SourceBlock0RowsPart6Item1, case6SourceBlock0RowsPart6Item2, case6SourceBlock0RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart6 :
    case6RowsForBlock0Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart6Item0 (case6BoolAndTrue case6SourceBlock0KeysPart6Item1 (case6BoolAndTrue case6SourceBlock0KeysPart6Item2 (case6BoolAndTrue case6SourceBlock0KeysPart6Item3 rfl))))

theorem case6SourceBlock0RowsPart7Item0 : case6RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart7Item0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28 (by decide))

theorem case6SourceBlock0RowsPart7Item1 : case6RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry29 case6BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart7Item1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry29 case6BEntryMem29 (by decide))

theorem case6SourceBlock0RowsPart7Item2 : case6RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart7Item2 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock0RowsPart7Item3 : case6RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart7Item3 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock0RowsPart7 : case6RowsForBlock0Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part7, List.all_cons, List.all_nil, case6SourceBlock0RowsPart7Item0, case6SourceBlock0RowsPart7Item1, case6SourceBlock0RowsPart7Item2, case6SourceBlock0RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart7 :
    case6RowsForBlock0Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart7Item0 (case6BoolAndTrue case6SourceBlock0KeysPart7Item1 (case6BoolAndTrue case6SourceBlock0KeysPart7Item2 (case6BoolAndTrue case6SourceBlock0KeysPart7Item3 rfl))))

private theorem case6SourceBlock0RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry32.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry33.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry34.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry35.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry36.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry37.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry38.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry39.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart8Item0 : case6RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart8Item0 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock0RowsPart8Item1 : case6RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart8Item1 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33 (by decide))

theorem case6SourceBlock0RowsPart8Item2 : case6RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart8Item2 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34 (by decide))

theorem case6SourceBlock0RowsPart8Item3 : case6RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart8Item3 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35 (by decide))

theorem case6SourceBlock0RowsPart8 : case6RowsForBlock0Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part8, List.all_cons, List.all_nil, case6SourceBlock0RowsPart8Item0, case6SourceBlock0RowsPart8Item1, case6SourceBlock0RowsPart8Item2, case6SourceBlock0RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart8 :
    case6RowsForBlock0Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart8Item0 (case6BoolAndTrue case6SourceBlock0KeysPart8Item1 (case6BoolAndTrue case6SourceBlock0KeysPart8Item2 (case6BoolAndTrue case6SourceBlock0KeysPart8Item3 rfl))))

theorem case6SourceBlock0RowsPart9Item0 : case6RowOk ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry36 case6BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart9Item0 : decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry36 case6BEntryMem36 (by decide))

theorem case6SourceBlock0RowsPart9Item1 : case6RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart9Item1 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock0RowsPart9Item2 : case6RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart9Item2 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock0RowsPart9Item3 : case6RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart9Item3 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39 (by decide))

theorem case6SourceBlock0RowsPart9 : case6RowsForBlock0Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part9, List.all_cons, List.all_nil, case6SourceBlock0RowsPart9Item0, case6SourceBlock0RowsPart9Item1, case6SourceBlock0RowsPart9Item2, case6SourceBlock0RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart9 :
    case6RowsForBlock0Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart9Item0 (case6BoolAndTrue case6SourceBlock0KeysPart9Item1 (case6BoolAndTrue case6SourceBlock0KeysPart9Item2 (case6BoolAndTrue case6SourceBlock0KeysPart9Item3 rfl))))

private theorem case6SourceBlock0RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry40.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry41.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry42.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry43.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry44.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry45.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry46.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry47.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart10Item0 : case6RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart10Item0 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40 (by decide))

theorem case6SourceBlock0RowsPart10Item1 : case6RowOk ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry41 case6BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart10Item1 : decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry41 case6BEntryMem41 (by decide))

theorem case6SourceBlock0RowsPart10Item2 : case6RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart10Item2 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42 (by decide))

theorem case6SourceBlock0RowsPart10Item3 : case6RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart10Item3 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43 (by decide))

theorem case6SourceBlock0RowsPart10 : case6RowsForBlock0Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part10, List.all_cons, List.all_nil, case6SourceBlock0RowsPart10Item0, case6SourceBlock0RowsPart10Item1, case6SourceBlock0RowsPart10Item2, case6SourceBlock0RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart10 :
    case6RowsForBlock0Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart10Item0 (case6BoolAndTrue case6SourceBlock0KeysPart10Item1 (case6BoolAndTrue case6SourceBlock0KeysPart10Item2 (case6BoolAndTrue case6SourceBlock0KeysPart10Item3 rfl))))

theorem case6SourceBlock0RowsPart11Item0 : case6RowOk ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry44 case6BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart11Item0 : decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry44 case6BEntryMem44 (by decide))

theorem case6SourceBlock0RowsPart11Item1 : case6RowOk ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry45 case6BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart11Item1 : decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry45 case6BEntryMem45 (by decide))

theorem case6SourceBlock0RowsPart11Item2 : case6RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart11Item2 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock0RowsPart11Item3 : case6RowOk ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart11Item3 : decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47 (by decide))

theorem case6SourceBlock0RowsPart11 : case6RowsForBlock0Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part11, List.all_cons, List.all_nil, case6SourceBlock0RowsPart11Item0, case6SourceBlock0RowsPart11Item1, case6SourceBlock0RowsPart11Item2, case6SourceBlock0RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart11 :
    case6RowsForBlock0Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart11Item0 (case6BoolAndTrue case6SourceBlock0KeysPart11Item1 (case6BoolAndTrue case6SourceBlock0KeysPart11Item2 (case6BoolAndTrue case6SourceBlock0KeysPart11Item3 rfl))))

private theorem case6SourceBlock0RowsPart12Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry48.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry49.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry50.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry51.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry52.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry53.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry54.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry55.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart12Item0 : case6RowOk ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart12Item0 : decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48 (by decide))

theorem case6SourceBlock0RowsPart12Item1 : case6RowOk ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry49 case6BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart12Item1 : decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry49 case6BEntryMem49 (by decide))

theorem case6SourceBlock0RowsPart12Item2 : case6RowOk ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart12Item2 : decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50 (by decide))

theorem case6SourceBlock0RowsPart12Item3 : case6RowOk ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry51 case6BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart12Item3 : decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry51 case6BEntryMem51 (by decide))

theorem case6SourceBlock0RowsPart12 : case6RowsForBlock0Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part12, List.all_cons, List.all_nil, case6SourceBlock0RowsPart12Item0, case6SourceBlock0RowsPart12Item1, case6SourceBlock0RowsPart12Item2, case6SourceBlock0RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart12 :
    case6RowsForBlock0Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart12Item0 (case6BoolAndTrue case6SourceBlock0KeysPart12Item1 (case6BoolAndTrue case6SourceBlock0KeysPart12Item2 (case6BoolAndTrue case6SourceBlock0KeysPart12Item3 rfl))))

theorem case6SourceBlock0RowsPart13Item0 : case6RowOk ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry52 case6BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart13Item0 : decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry52 case6BEntryMem52 (by decide))

theorem case6SourceBlock0RowsPart13Item1 : case6RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart13Item1 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53 (by decide))

theorem case6SourceBlock0RowsPart13Item2 : case6RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart13Item2 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54 (by decide))

theorem case6SourceBlock0RowsPart13Item3 : case6RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry55 case6BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart12Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart13Item3 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry55 case6BEntryMem55 (by decide))

theorem case6SourceBlock0RowsPart13 : case6RowsForBlock0Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part13, List.all_cons, List.all_nil, case6SourceBlock0RowsPart13Item0, case6SourceBlock0RowsPart13Item1, case6SourceBlock0RowsPart13Item2, case6SourceBlock0RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart13 :
    case6RowsForBlock0Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart13Item0 (case6BoolAndTrue case6SourceBlock0KeysPart13Item1 (case6BoolAndTrue case6SourceBlock0KeysPart13Item2 (case6BoolAndTrue case6SourceBlock0KeysPart13Item3 rfl))))

private theorem case6SourceBlock0RowsPart14Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry56.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry57.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry58.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry59.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry61.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry63.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart14Item0 : case6RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry56 case6BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).1).1).1)
theorem case6SourceBlock0KeysPart14Item0 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry56 case6BEntryMem56 (by decide))

theorem case6SourceBlock0RowsPart14Item1 : case6RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry57 case6BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).1).1).2)
theorem case6SourceBlock0KeysPart14Item1 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry57 case6BEntryMem57 (by decide))

theorem case6SourceBlock0RowsPart14Item2 : case6RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry58 case6BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart14Item2 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry58 case6BEntryMem58 (by decide))

theorem case6SourceBlock0RowsPart14Item3 : case6RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart14Item3 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock0RowsPart14 : case6RowsForBlock0Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part14, List.all_cons, List.all_nil, case6SourceBlock0RowsPart14Item0, case6SourceBlock0RowsPart14Item1, case6SourceBlock0RowsPart14Item2, case6SourceBlock0RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart14 :
    case6RowsForBlock0Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart14Item0 (case6BoolAndTrue case6SourceBlock0KeysPart14Item1 (case6BoolAndTrue case6SourceBlock0KeysPart14Item2 (case6BoolAndTrue case6SourceBlock0KeysPart14Item3 rfl))))

theorem case6SourceBlock0RowsPart15Item0 : case6RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart15Item0 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock0RowsPart15Item1 : case6RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart15Item1 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock0RowsPart15Item2 : case6RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart15Item2 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock0RowsPart15Item3 : case6RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart14Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart15Item3 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock0RowsPart15 : case6RowsForBlock0Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part15, List.all_cons, List.all_nil, case6SourceBlock0RowsPart15Item0, case6SourceBlock0RowsPart15Item1, case6SourceBlock0RowsPart15Item2, case6SourceBlock0RowsPart15Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart15 :
    case6RowsForBlock0Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart15Item0 (case6BoolAndTrue case6SourceBlock0KeysPart15Item1 (case6BoolAndTrue case6SourceBlock0KeysPart15Item2 (case6BoolAndTrue case6SourceBlock0KeysPart15Item3 rfl))))

private theorem case6SourceBlock0RowsPart16Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry64.2) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry66.2))) && (((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry68.2)) && ((sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 0) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock0RowsPart16Item0 : case6RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).1).1)
theorem case6SourceBlock0KeysPart16Item0 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock0RowsPart16Item1 : case6RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).1).2).1)
theorem case6SourceBlock0KeysPart16Item1 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock0RowsPart16Item2 : case6RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).1).2).2)
theorem case6SourceBlock0KeysPart16Item2 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock0RowsPart16Item3 : case6RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).2).1).1)
theorem case6SourceBlock0KeysPart16Item3 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock0RowsPart16 : case6RowsForBlock0Part16.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part16, List.all_cons, List.all_nil, case6SourceBlock0RowsPart16Item0, case6SourceBlock0RowsPart16Item1, case6SourceBlock0RowsPart16Item2, case6SourceBlock0RowsPart16Item3, Bool.true_and]

theorem case6SourceBlock0KeysPart16 :
    case6RowsForBlock0Part16.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart16Item0 (case6BoolAndTrue case6SourceBlock0KeysPart16Item1 (case6BoolAndTrue case6SourceBlock0KeysPart16Item2 (case6BoolAndTrue case6SourceBlock0KeysPart16Item3 rfl))))

theorem case6SourceBlock0RowsPart17Item0 : case6RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).2).1).2)
theorem case6SourceBlock0KeysPart17Item0 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock0RowsPart17Item1 : case6RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).2).2).1)
theorem case6SourceBlock0KeysPart17Item1 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock0RowsPart17Item2 : case6RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock0RowsPart16Item0_batch).2).2).2)
theorem case6SourceBlock0KeysPart17Item2 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock0RowsPart17 : case6RowsForBlock0Part17.all case6RowOk = true := by
  simp only [case6RowsForBlock0Part17, List.all_cons, List.all_nil, case6SourceBlock0RowsPart17Item0, case6SourceBlock0RowsPart17Item1, case6SourceBlock0RowsPart17Item2, Bool.true_and]

theorem case6SourceBlock0KeysPart17 :
    case6RowsForBlock0Part17.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock0KeysPart17Item0 (case6BoolAndTrue case6SourceBlock0KeysPart17Item1 (case6BoolAndTrue case6SourceBlock0KeysPart17Item2 rfl)))

theorem case6SourceBlock0Rows :
    case6RangeCheck case6ActualBlockRowsOK 0 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock0.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock0RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock0RowsPart0 p hp

theorem case6SourceBlock0Keys :
    case6RangeCheck case6ActualBlockKeysOK 0 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock0KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock0KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock1Enum :
    case6RangeCheck case6RowBlockCheck 1 1 = true :=
  case6BoundedRows_check 1 (by decide +kernel)

private theorem case6SourceBlock1RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry7.2)))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart0Item0 : case6RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock1KeysPart0Item0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock1RowsPart0Item1 : case6RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock1KeysPart0Item1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock1RowsPart0Item2 : case6RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock1KeysPart0Item2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock1RowsPart0Item3 : case6RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock1KeysPart0Item3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock1RowsPart0 : case6RowsForBlock1Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part0, List.all_cons, List.all_nil, case6SourceBlock1RowsPart0Item0, case6SourceBlock1RowsPart0Item1, case6SourceBlock1RowsPart0Item2, case6SourceBlock1RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart0 :
    case6RowsForBlock1Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart0Item0 (case6BoolAndTrue case6SourceBlock1KeysPart0Item1 (case6BoolAndTrue case6SourceBlock1KeysPart0Item2 (case6BoolAndTrue case6SourceBlock1KeysPart0Item3 rfl))))

theorem case6SourceBlock1RowsPart1Item0 : case6RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock1KeysPart1Item0 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock1RowsPart1Item1 : case6RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock1KeysPart1Item1 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock1RowsPart1Item2 : case6RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock1KeysPart1Item2 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock1RowsPart1Item3 : case6RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock1KeysPart1Item3 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock1RowsPart1 : case6RowsForBlock1Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part1, List.all_cons, List.all_nil, case6SourceBlock1RowsPart1Item0, case6SourceBlock1RowsPart1Item1, case6SourceBlock1RowsPart1Item2, case6SourceBlock1RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart1 :
    case6RowsForBlock1Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart1Item0 (case6BoolAndTrue case6SourceBlock1KeysPart1Item1 (case6BoolAndTrue case6SourceBlock1KeysPart1Item2 (case6BoolAndTrue case6SourceBlock1KeysPart1Item3 rfl))))

private theorem case6SourceBlock1RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry11.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry13.2))) && (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry14.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry15.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry19.2)))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart2Item0 : case6RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock1KeysPart2Item0 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock1RowsPart2Item1 : case6RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock1KeysPart2Item1 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock1RowsPart2Item2 : case6RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock1KeysPart2Item2 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock1RowsPart2Item3 : case6RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock1KeysPart2Item3 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock1RowsPart2 : case6RowsForBlock1Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part2, List.all_cons, List.all_nil, case6SourceBlock1RowsPart2Item0, case6SourceBlock1RowsPart2Item1, case6SourceBlock1RowsPart2Item2, case6SourceBlock1RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart2 :
    case6RowsForBlock1Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart2Item0 (case6BoolAndTrue case6SourceBlock1KeysPart2Item1 (case6BoolAndTrue case6SourceBlock1KeysPart2Item2 (case6BoolAndTrue case6SourceBlock1KeysPart2Item3 rfl))))

theorem case6SourceBlock1RowsPart3Item0 : case6RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock1KeysPart3Item0 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock1RowsPart3Item1 : case6RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock1KeysPart3Item1 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock1RowsPart3Item2 : case6RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock1KeysPart3Item2 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock1RowsPart3Item3 : case6RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock1KeysPart3Item3 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock1RowsPart3 : case6RowsForBlock1Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part3, List.all_cons, List.all_nil, case6SourceBlock1RowsPart3Item0, case6SourceBlock1RowsPart3Item1, case6SourceBlock1RowsPart3Item2, case6SourceBlock1RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart3 :
    case6RowsForBlock1Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart3Item0 (case6BoolAndTrue case6SourceBlock1KeysPart3Item1 (case6BoolAndTrue case6SourceBlock1KeysPart3Item2 (case6BoolAndTrue case6SourceBlock1KeysPart3Item3 rfl))))

private theorem case6SourceBlock1RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry21.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry24.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry25.2))) && (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry31.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry32.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry37.2)))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart4Item0 : case6RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock1KeysPart4Item0 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock1RowsPart4Item1 : case6RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock1KeysPart4Item1 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock1RowsPart4Item2 : case6RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock1KeysPart4Item2 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock1RowsPart4Item3 : case6RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock1KeysPart4Item3 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock1RowsPart4 : case6RowsForBlock1Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part4, List.all_cons, List.all_nil, case6SourceBlock1RowsPart4Item0, case6SourceBlock1RowsPart4Item1, case6SourceBlock1RowsPart4Item2, case6SourceBlock1RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart4 :
    case6RowsForBlock1Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart4Item0 (case6BoolAndTrue case6SourceBlock1KeysPart4Item1 (case6BoolAndTrue case6SourceBlock1KeysPart4Item2 (case6BoolAndTrue case6SourceBlock1KeysPart4Item3 rfl))))

theorem case6SourceBlock1RowsPart5Item0 : case6RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock1KeysPart5Item0 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock1RowsPart5Item1 : case6RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock1KeysPart5Item1 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock1RowsPart5Item2 : case6RowOk ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock1KeysPart5Item2 : decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock1RowsPart5Item3 : case6RowOk ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock1KeysPart5Item3 : decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock1RowsPart5 : case6RowsForBlock1Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part5, List.all_cons, List.all_nil, case6SourceBlock1RowsPart5Item0, case6SourceBlock1RowsPart5Item1, case6SourceBlock1RowsPart5Item2, case6SourceBlock1RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart5 :
    case6RowsForBlock1Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart5Item0 (case6BoolAndTrue case6SourceBlock1KeysPart5Item1 (case6BoolAndTrue case6SourceBlock1KeysPart5Item2 (case6BoolAndTrue case6SourceBlock1KeysPart5Item3 rfl))))

private theorem case6SourceBlock1RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry53.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry54.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry64.2)))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart6Item0 : case6RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock1KeysPart6Item0 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53 (by decide))

theorem case6SourceBlock1RowsPart6Item1 : case6RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock1KeysPart6Item1 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54 (by decide))

theorem case6SourceBlock1RowsPart6Item2 : case6RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock1KeysPart6Item2 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock1RowsPart6Item3 : case6RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock1KeysPart6Item3 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock1RowsPart6 : case6RowsForBlock1Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part6, List.all_cons, List.all_nil, case6SourceBlock1RowsPart6Item0, case6SourceBlock1RowsPart6Item1, case6SourceBlock1RowsPart6Item2, case6SourceBlock1RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart6 :
    case6RowsForBlock1Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart6Item0 (case6BoolAndTrue case6SourceBlock1KeysPart6Item1 (case6BoolAndTrue case6SourceBlock1KeysPart6Item2 (case6BoolAndTrue case6SourceBlock1KeysPart6Item3 rfl))))

theorem case6SourceBlock1RowsPart7Item0 : case6RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock1KeysPart7Item0 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock1RowsPart7Item1 : case6RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock1KeysPart7Item1 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock1RowsPart7Item2 : case6RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock1KeysPart7Item2 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock1RowsPart7Item3 : case6RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock1KeysPart7Item3 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock1RowsPart7 : case6RowsForBlock1Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part7, List.all_cons, List.all_nil, case6SourceBlock1RowsPart7Item0, case6SourceBlock1RowsPart7Item1, case6SourceBlock1RowsPart7Item2, case6SourceBlock1RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart7 :
    case6RowsForBlock1Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart7Item0 (case6BoolAndTrue case6SourceBlock1KeysPart7Item1 (case6BoolAndTrue case6SourceBlock1KeysPart7Item2 (case6BoolAndTrue case6SourceBlock1KeysPart7Item3 rfl))))

private theorem case6SourceBlock1RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry65.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry67.2))) && (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry68.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry72.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart8Item0 : case6RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock1KeysPart8Item0 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock1RowsPart8Item1 : case6RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock1KeysPart8Item1 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock1RowsPart8Item2 : case6RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock1KeysPart8Item2 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock1RowsPart8Item3 : case6RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock1KeysPart8Item3 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock1RowsPart8 : case6RowsForBlock1Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part8, List.all_cons, List.all_nil, case6SourceBlock1RowsPart8Item0, case6SourceBlock1RowsPart8Item1, case6SourceBlock1RowsPart8Item2, case6SourceBlock1RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart8 :
    case6RowsForBlock1Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart8Item0 (case6BoolAndTrue case6SourceBlock1KeysPart8Item1 (case6BoolAndTrue case6SourceBlock1KeysPart8Item2 (case6BoolAndTrue case6SourceBlock1KeysPart8Item3 rfl))))

theorem case6SourceBlock1RowsPart9Item0 : case6RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock1KeysPart9Item0 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock1RowsPart9Item1 : case6RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock1KeysPart9Item1 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock1RowsPart9Item2 : case6RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock1KeysPart9Item2 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock1RowsPart9Item3 : case6RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock1KeysPart9Item3 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock1RowsPart9 : case6RowsForBlock1Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part9, List.all_cons, List.all_nil, case6SourceBlock1RowsPart9Item0, case6SourceBlock1RowsPart9Item1, case6SourceBlock1RowsPart9Item2, case6SourceBlock1RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart9 :
    case6RowsForBlock1Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart9Item0 (case6BoolAndTrue case6SourceBlock1KeysPart9Item1 (case6BoolAndTrue case6SourceBlock1KeysPart9Item2 (case6BoolAndTrue case6SourceBlock1KeysPart9Item3 rfl))))

private theorem case6SourceBlock1RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry74.2)) && ((sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 1) case6BEntry76.2))) = true := by decide +kernel

theorem case6SourceBlock1RowsPart10Item0 : case6RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart10Item0_batch).1).1)
theorem case6SourceBlock1KeysPart10Item0 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock1RowsPart10Item1 : case6RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart10Item0_batch).1).2)
theorem case6SourceBlock1KeysPart10Item1 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock1RowsPart10Item2 : case6RowOk ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart10Item0_batch).2).1)
theorem case6SourceBlock1KeysPart10Item2 : decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock1RowsPart10Item3 : case6RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock1RowsPart10Item0_batch).2).2)
theorem case6SourceBlock1KeysPart10Item3 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock1RowsPart10 : case6RowsForBlock1Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock1Part10, List.all_cons, List.all_nil, case6SourceBlock1RowsPart10Item0, case6SourceBlock1RowsPart10Item1, case6SourceBlock1RowsPart10Item2, case6SourceBlock1RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock1KeysPart10 :
    case6RowsForBlock1Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock1KeysPart10Item0 (case6BoolAndTrue case6SourceBlock1KeysPart10Item1 (case6BoolAndTrue case6SourceBlock1KeysPart10Item2 (case6BoolAndTrue case6SourceBlock1KeysPart10Item3 rfl))))

theorem case6SourceBlock1Rows :
    case6RangeCheck case6ActualBlockRowsOK 1 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock1.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock1RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock1RowsPart0 p hp

theorem case6SourceBlock1Keys :
    case6RangeCheck case6ActualBlockKeysOK 1 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock1KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock1KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock2Enum :
    case6RangeCheck case6RowBlockCheck 2 1 = true :=
  case6BoundedRows_check 2 (by decide +kernel)

private theorem case6SourceBlock2RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry11.2)))) = true := by decide +kernel

theorem case6SourceBlock2RowsPart0Item0 : case6RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock2KeysPart0Item0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock2RowsPart0Item1 : case6RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock2KeysPart0Item1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock2RowsPart0Item2 : case6RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock2KeysPart0Item2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock2RowsPart0Item3 : case6RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock2KeysPart0Item3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock2RowsPart0 : case6RowsForBlock2Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part0, List.all_cons, List.all_nil, case6SourceBlock2RowsPart0Item0, case6SourceBlock2RowsPart0Item1, case6SourceBlock2RowsPart0Item2, case6SourceBlock2RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart0 :
    case6RowsForBlock2Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart0Item0 (case6BoolAndTrue case6SourceBlock2KeysPart0Item1 (case6BoolAndTrue case6SourceBlock2KeysPart0Item2 (case6BoolAndTrue case6SourceBlock2KeysPart0Item3 rfl))))

theorem case6SourceBlock2RowsPart1Item0 : case6RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock2KeysPart1Item0 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock2RowsPart1Item1 : case6RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock2KeysPart1Item1 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock2RowsPart1Item2 : case6RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock2KeysPart1Item2 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock2RowsPart1Item3 : case6RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock2KeysPart1Item3 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock2RowsPart1 : case6RowsForBlock2Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part1, List.all_cons, List.all_nil, case6SourceBlock2RowsPart1Item0, case6SourceBlock2RowsPart1Item1, case6SourceBlock2RowsPart1Item2, case6SourceBlock2RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart1 :
    case6RowsForBlock2Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart1Item0 (case6BoolAndTrue case6SourceBlock2KeysPart1Item1 (case6BoolAndTrue case6SourceBlock2KeysPart1Item2 (case6BoolAndTrue case6SourceBlock2KeysPart1Item3 rfl))))

private theorem case6SourceBlock2RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry13.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry19.2))) && (((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry62.2)))) = true := by decide +kernel

theorem case6SourceBlock2RowsPart2Item0 : case6RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock2KeysPart2Item0 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock2RowsPart2Item1 : case6RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock2KeysPart2Item1 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock2RowsPart2Item2 : case6RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock2KeysPart2Item2 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock2RowsPart2Item3 : case6RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock2KeysPart2Item3 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock2RowsPart2 : case6RowsForBlock2Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part2, List.all_cons, List.all_nil, case6SourceBlock2RowsPart2Item0, case6SourceBlock2RowsPart2Item1, case6SourceBlock2RowsPart2Item2, case6SourceBlock2RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart2 :
    case6RowsForBlock2Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart2Item0 (case6BoolAndTrue case6SourceBlock2KeysPart2Item1 (case6BoolAndTrue case6SourceBlock2KeysPart2Item2 (case6BoolAndTrue case6SourceBlock2KeysPart2Item3 rfl))))

theorem case6SourceBlock2RowsPart3Item0 : case6RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock2KeysPart3Item0 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock2RowsPart3Item1 : case6RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock2KeysPart3Item1 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock2RowsPart3Item2 : case6RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock2KeysPart3Item2 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock2RowsPart3Item3 : case6RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock2KeysPart3Item3 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock2RowsPart3 : case6RowsForBlock2Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part3, List.all_cons, List.all_nil, case6SourceBlock2RowsPart3Item0, case6SourceBlock2RowsPart3Item1, case6SourceBlock2RowsPart3Item2, case6SourceBlock2RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart3 :
    case6RowsForBlock2Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart3Item0 (case6BoolAndTrue case6SourceBlock2KeysPart3Item1 (case6BoolAndTrue case6SourceBlock2KeysPart3Item2 (case6BoolAndTrue case6SourceBlock2KeysPart3Item3 rfl))))

private theorem case6SourceBlock2RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry64.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry77.2))) && (((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry68.2)))) = true := by decide +kernel

theorem case6SourceBlock2RowsPart4Item0 : case6RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock2KeysPart4Item0 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock2RowsPart4Item1 : case6RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock2KeysPart4Item1 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock2RowsPart4Item2 : case6RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock2KeysPart4Item2 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock2RowsPart4Item3 : case6RowOk ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock2KeysPart4Item3 : decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock2RowsPart4 : case6RowsForBlock2Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part4, List.all_cons, List.all_nil, case6SourceBlock2RowsPart4Item0, case6SourceBlock2RowsPart4Item1, case6SourceBlock2RowsPart4Item2, case6SourceBlock2RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart4 :
    case6RowsForBlock2Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart4Item0 (case6BoolAndTrue case6SourceBlock2KeysPart4Item1 (case6BoolAndTrue case6SourceBlock2KeysPart4Item2 (case6BoolAndTrue case6SourceBlock2KeysPart4Item3 rfl))))

theorem case6SourceBlock2RowsPart5Item0 : case6RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock2KeysPart5Item0 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock2RowsPart5Item1 : case6RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock2KeysPart5Item1 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock2RowsPart5Item2 : case6RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock2KeysPart5Item2 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock2RowsPart5Item3 : case6RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock2KeysPart5Item3 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock2RowsPart5 : case6RowsForBlock2Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part5, List.all_cons, List.all_nil, case6SourceBlock2RowsPart5Item0, case6SourceBlock2RowsPart5Item1, case6SourceBlock2RowsPart5Item2, case6SourceBlock2RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart5 :
    case6RowsForBlock2Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart5Item0 (case6BoolAndTrue case6SourceBlock2KeysPart5Item1 (case6BoolAndTrue case6SourceBlock2KeysPart5Item2 (case6BoolAndTrue case6SourceBlock2KeysPart5Item3 rfl))))

private theorem case6SourceBlock2RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry78.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry70.2))) && (((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry79.2)) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry80.2)))) = true := by decide +kernel

theorem case6SourceBlock2RowsPart6Item0 : case6RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock2KeysPart6Item0 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock2RowsPart6Item1 : case6RowOk ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock2KeysPart6Item1 : decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock2RowsPart6Item2 : case6RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock2KeysPart6Item2 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock2RowsPart6Item3 : case6RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock2KeysPart6Item3 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock2RowsPart6 : case6RowsForBlock2Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part6, List.all_cons, List.all_nil, case6SourceBlock2RowsPart6Item0, case6SourceBlock2RowsPart6Item1, case6SourceBlock2RowsPart6Item2, case6SourceBlock2RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart6 :
    case6RowsForBlock2Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart6Item0 (case6BoolAndTrue case6SourceBlock2KeysPart6Item1 (case6BoolAndTrue case6SourceBlock2KeysPart6Item2 (case6BoolAndTrue case6SourceBlock2KeysPart6Item3 rfl))))

theorem case6SourceBlock2RowsPart7Item0 : case6RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock2KeysPart7Item0 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock2RowsPart7Item1 : case6RowOk ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock2KeysPart7Item1 : decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock2RowsPart7Item2 : case6RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock2KeysPart7Item2 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock2RowsPart7Item3 : case6RowOk ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock2KeysPart7Item3 : decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock2RowsPart7 : case6RowsForBlock2Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part7, List.all_cons, List.all_nil, case6SourceBlock2RowsPart7Item0, case6SourceBlock2RowsPart7Item1, case6SourceBlock2RowsPart7Item2, case6SourceBlock2RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart7 :
    case6RowsForBlock2Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart7Item0 (case6BoolAndTrue case6SourceBlock2KeysPart7Item1 (case6BoolAndTrue case6SourceBlock2KeysPart7Item2 (case6BoolAndTrue case6SourceBlock2KeysPart7Item3 rfl))))

private theorem case6SourceBlock2RowsPart8Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry75.2) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry81.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry82.2))) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry83.2) && ((sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry76.2) && (sparseRow (case6LookupBlock case6BlockCache 2) case6BEntry84.2)))) = true := by decide +kernel

theorem case6SourceBlock2RowsPart8Item0 : case6RowOk ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).1).1)
theorem case6SourceBlock2KeysPart8Item0 : decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock2RowsPart8Item1 : case6RowOk ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock2KeysPart8Item1 : decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock2RowsPart8Item2 : case6RowOk ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock2KeysPart8Item2 : decide (((2,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock2RowsPart8Item3 : case6RowOk ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).2).1)
theorem case6SourceBlock2KeysPart8Item3 : decide (((2,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock2RowsPart8 : case6RowsForBlock2Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part8, List.all_cons, List.all_nil, case6SourceBlock2RowsPart8Item0, case6SourceBlock2RowsPart8Item1, case6SourceBlock2RowsPart8Item2, case6SourceBlock2RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock2KeysPart8 :
    case6RowsForBlock2Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart8Item0 (case6BoolAndTrue case6SourceBlock2KeysPart8Item1 (case6BoolAndTrue case6SourceBlock2KeysPart8Item2 (case6BoolAndTrue case6SourceBlock2KeysPart8Item3 rfl))))

theorem case6SourceBlock2RowsPart9Item0 : case6RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock2KeysPart9Item0 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock2RowsPart9Item1 : case6RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock2RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock2KeysPart9Item1 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock2RowsPart9 : case6RowsForBlock2Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock2Part9, List.all_cons, List.all_nil, case6SourceBlock2RowsPart9Item0, case6SourceBlock2RowsPart9Item1, Bool.true_and]

theorem case6SourceBlock2KeysPart9 :
    case6RowsForBlock2Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock2KeysPart9Item0 (case6BoolAndTrue case6SourceBlock2KeysPart9Item1 rfl))

theorem case6SourceBlock2Rows :
    case6RangeCheck case6ActualBlockRowsOK 2 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock2.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock2RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock2RowsPart0 p hp

theorem case6SourceBlock2Keys :
    case6RangeCheck case6ActualBlockKeysOK 2 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock2KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock2KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock3Enum :
    case6RangeCheck case6RowBlockCheck 3 1 = true :=
  case6BoundedRows_check 3 (by decide +kernel)

private theorem case6SourceBlock3RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry11.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry60.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart0Item0 : case6RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock3KeysPart0Item0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock3RowsPart0Item1 : case6RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock3KeysPart0Item1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock3RowsPart0Item2 : case6RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock3KeysPart0Item2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock3RowsPart0Item3 : case6RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock3KeysPart0Item3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock3RowsPart0 : case6RowsForBlock3Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part0, List.all_cons, List.all_nil, case6SourceBlock3RowsPart0Item0, case6SourceBlock3RowsPart0Item1, case6SourceBlock3RowsPart0Item2, case6SourceBlock3RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart0 :
    case6RowsForBlock3Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart0Item0 (case6BoolAndTrue case6SourceBlock3KeysPart0Item1 (case6BoolAndTrue case6SourceBlock3KeysPart0Item2 (case6BoolAndTrue case6SourceBlock3KeysPart0Item3 rfl))))

theorem case6SourceBlock3RowsPart1Item0 : case6RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock3KeysPart1Item0 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock3RowsPart1Item1 : case6RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock3KeysPart1Item1 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock3RowsPart1Item2 : case6RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart1Item2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock3RowsPart1Item3 : case6RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart1Item3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock3RowsPart1 : case6RowsForBlock3Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part1, List.all_cons, List.all_nil, case6SourceBlock3RowsPart1Item0, case6SourceBlock3RowsPart1Item1, case6SourceBlock3RowsPart1Item2, case6SourceBlock3RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart1 :
    case6RowsForBlock3Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart1Item0 (case6BoolAndTrue case6SourceBlock3KeysPart1Item1 (case6BoolAndTrue case6SourceBlock3KeysPart1Item2 (case6BoolAndTrue case6SourceBlock3KeysPart1Item3 rfl))))

private theorem case6SourceBlock3RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry64.2))) && (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry77.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry85.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry65.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart2Item0 : case6RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock3KeysPart2Item0 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock3RowsPart2Item1 : case6RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock3KeysPart2Item1 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock3RowsPart2Item2 : case6RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock3KeysPart2Item2 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock3RowsPart2Item3 : case6RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock3KeysPart2Item3 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock3RowsPart2 : case6RowsForBlock3Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part2, List.all_cons, List.all_nil, case6SourceBlock3RowsPart2Item0, case6SourceBlock3RowsPart2Item1, case6SourceBlock3RowsPart2Item2, case6SourceBlock3RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart2 :
    case6RowsForBlock3Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart2Item0 (case6BoolAndTrue case6SourceBlock3KeysPart2Item1 (case6BoolAndTrue case6SourceBlock3KeysPart2Item2 (case6BoolAndTrue case6SourceBlock3KeysPart2Item3 rfl))))

theorem case6SourceBlock3RowsPart3Item0 : case6RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock3KeysPart3Item0 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock3RowsPart3Item1 : case6RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock3KeysPart3Item1 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock3RowsPart3Item2 : case6RowOk ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart3Item2 : decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock3RowsPart3Item3 : case6RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart3Item3 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock3RowsPart3 : case6RowsForBlock3Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part3, List.all_cons, List.all_nil, case6SourceBlock3RowsPart3Item0, case6SourceBlock3RowsPart3Item1, case6SourceBlock3RowsPart3Item2, case6SourceBlock3RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart3 :
    case6RowsForBlock3Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart3Item0 (case6BoolAndTrue case6SourceBlock3KeysPart3Item1 (case6BoolAndTrue case6SourceBlock3KeysPart3Item2 (case6BoolAndTrue case6SourceBlock3KeysPart3Item3 rfl))))

private theorem case6SourceBlock3RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry67.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry68.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry72.2))) && (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry78.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry86.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart4Item0 : case6RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock3KeysPart4Item0 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock3RowsPart4Item1 : case6RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock3KeysPart4Item1 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock3RowsPart4Item2 : case6RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock3KeysPart4Item2 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock3RowsPart4Item3 : case6RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock3KeysPart4Item3 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock3RowsPart4 : case6RowsForBlock3Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part4, List.all_cons, List.all_nil, case6SourceBlock3RowsPart4Item0, case6SourceBlock3RowsPart4Item1, case6SourceBlock3RowsPart4Item2, case6SourceBlock3RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart4 :
    case6RowsForBlock3Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart4Item0 (case6BoolAndTrue case6SourceBlock3KeysPart4Item1 (case6BoolAndTrue case6SourceBlock3KeysPart4Item2 (case6BoolAndTrue case6SourceBlock3KeysPart4Item3 rfl))))

theorem case6SourceBlock3RowsPart5Item0 : case6RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock3KeysPart5Item0 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock3RowsPart5Item1 : case6RowOk ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock3KeysPart5Item1 : decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock3RowsPart5Item2 : case6RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart5Item2 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock3RowsPart5Item3 : case6RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart5Item3 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock3RowsPart5 : case6RowsForBlock3Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part5, List.all_cons, List.all_nil, case6SourceBlock3RowsPart5Item0, case6SourceBlock3RowsPart5Item1, case6SourceBlock3RowsPart5Item2, case6SourceBlock3RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart5 :
    case6RowsForBlock3Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart5Item0 (case6BoolAndTrue case6SourceBlock3KeysPart5Item1 (case6BoolAndTrue case6SourceBlock3KeysPart5Item2 (case6BoolAndTrue case6SourceBlock3KeysPart5Item3 rfl))))

private theorem case6SourceBlock3RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry79.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry87.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry74.2))) && (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry80.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry88.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry89.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry75.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart6Item0 : case6RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock3KeysPart6Item0 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock3RowsPart6Item1 : case6RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock3KeysPart6Item1 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock3RowsPart6Item2 : case6RowOk ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock3KeysPart6Item2 : decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock3RowsPart6Item3 : case6RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock3KeysPart6Item3 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock3RowsPart6 : case6RowsForBlock3Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part6, List.all_cons, List.all_nil, case6SourceBlock3RowsPart6Item0, case6SourceBlock3RowsPart6Item1, case6SourceBlock3RowsPart6Item2, case6SourceBlock3RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart6 :
    case6RowsForBlock3Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart6Item0 (case6BoolAndTrue case6SourceBlock3KeysPart6Item1 (case6BoolAndTrue case6SourceBlock3KeysPart6Item2 (case6BoolAndTrue case6SourceBlock3KeysPart6Item3 rfl))))

theorem case6SourceBlock3RowsPart7Item0 : case6RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock3KeysPart7Item0 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock3RowsPart7Item1 : case6RowOk ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock3KeysPart7Item1 : decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock3RowsPart7Item2 : case6RowOk ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart7Item2 : decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock3RowsPart7Item3 : case6RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart7Item3 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock3RowsPart7 : case6RowsForBlock3Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part7, List.all_cons, List.all_nil, case6SourceBlock3RowsPart7Item0, case6SourceBlock3RowsPart7Item1, case6SourceBlock3RowsPart7Item2, case6SourceBlock3RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart7 :
    case6RowsForBlock3Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart7Item0 (case6BoolAndTrue case6SourceBlock3KeysPart7Item1 (case6BoolAndTrue case6SourceBlock3KeysPart7Item2 (case6BoolAndTrue case6SourceBlock3KeysPart7Item3 rfl))))

private theorem case6SourceBlock3RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry81.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry82.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry90.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry91.2))) && (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry83.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry92.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry93.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry94.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart8Item0 : case6RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock3KeysPart8Item0 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock3RowsPart8Item1 : case6RowOk ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock3KeysPart8Item1 : decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock3RowsPart8Item2 : case6RowOk ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock3KeysPart8Item2 : decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock3RowsPart8Item3 : case6RowOk ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock3KeysPart8Item3 : decide (((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock3RowsPart8 : case6RowsForBlock3Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part8, List.all_cons, List.all_nil, case6SourceBlock3RowsPart8Item0, case6SourceBlock3RowsPart8Item1, case6SourceBlock3RowsPart8Item2, case6SourceBlock3RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart8 :
    case6RowsForBlock3Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart8Item0 (case6BoolAndTrue case6SourceBlock3KeysPart8Item1 (case6BoolAndTrue case6SourceBlock3KeysPart8Item2 (case6BoolAndTrue case6SourceBlock3KeysPart8Item3 rfl))))

theorem case6SourceBlock3RowsPart9Item0 : case6RowOk ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock3KeysPart9Item0 : decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock3RowsPart9Item1 : case6RowOk ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock3KeysPart9Item1 : decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock3RowsPart9Item2 : case6RowOk ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart9Item2 : decide (((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock3RowsPart9Item3 : case6RowOk ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart9Item3 : decide (((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock3RowsPart9 : case6RowsForBlock3Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part9, List.all_cons, List.all_nil, case6SourceBlock3RowsPart9Item0, case6SourceBlock3RowsPart9Item1, case6SourceBlock3RowsPart9Item2, case6SourceBlock3RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart9 :
    case6RowsForBlock3Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart9Item0 (case6BoolAndTrue case6SourceBlock3KeysPart9Item1 (case6BoolAndTrue case6SourceBlock3KeysPart9Item2 (case6BoolAndTrue case6SourceBlock3KeysPart9Item3 rfl))))

private theorem case6SourceBlock3RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry95.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry76.2)) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry84.2) && ((sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry96.2) && (sparseRow (case6LookupBlock case6BlockCache 3) case6BEntry97.2)))) = true := by decide +kernel

theorem case6SourceBlock3RowsPart10Item0 : case6RowOk ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart10Item0_batch).1).1)
theorem case6SourceBlock3KeysPart10Item0 : decide (((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock3RowsPart10Item1 : case6RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart10Item0_batch).1).2)
theorem case6SourceBlock3KeysPart10Item1 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock3RowsPart10Item2 : case6RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart10Item0_batch).2).1)
theorem case6SourceBlock3KeysPart10Item2 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock3RowsPart10Item3 : case6RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock3KeysPart10Item3 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96 (by decide))

theorem case6SourceBlock3RowsPart10 : case6RowsForBlock3Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part10, List.all_cons, List.all_nil, case6SourceBlock3RowsPart10Item0, case6SourceBlock3RowsPart10Item1, case6SourceBlock3RowsPart10Item2, case6SourceBlock3RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock3KeysPart10 :
    case6RowsForBlock3Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart10Item0 (case6BoolAndTrue case6SourceBlock3KeysPart10Item1 (case6BoolAndTrue case6SourceBlock3KeysPart10Item2 (case6BoolAndTrue case6SourceBlock3KeysPart10Item3 rfl))))

theorem case6SourceBlock3RowsPart11Item0 : case6RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock3RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock3KeysPart11Item0 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97 (by decide))

theorem case6SourceBlock3RowsPart11 : case6RowsForBlock3Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock3Part11, List.all_cons, List.all_nil, case6SourceBlock3RowsPart11Item0, Bool.true_and]

theorem case6SourceBlock3KeysPart11 :
    case6RowsForBlock3Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock3KeysPart11Item0 rfl)

theorem case6SourceBlock3Rows :
    case6RangeCheck case6ActualBlockRowsOK 3 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock3.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock3RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock3RowsPart0 p hp

theorem case6SourceBlock3Keys :
    case6RangeCheck case6ActualBlockKeysOK 3 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock3KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock3KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock4Enum :
    case6RangeCheck case6RowBlockCheck 4 1 = true :=
  case6BoundedRows_check 4 (by decide +kernel)

private theorem case6SourceBlock4RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry64.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart0Item0 : case6RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart0Item0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock4RowsPart0Item1 : case6RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart0Item1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock4RowsPart0Item2 : case6RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart0Item2 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock4RowsPart0Item3 : case6RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart0Item3 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock4RowsPart0 : case6RowsForBlock4Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part0, List.all_cons, List.all_nil, case6SourceBlock4RowsPart0Item0, case6SourceBlock4RowsPart0Item1, case6SourceBlock4RowsPart0Item2, case6SourceBlock4RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart0 :
    case6RowsForBlock4Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart0Item0 (case6BoolAndTrue case6SourceBlock4KeysPart0Item1 (case6BoolAndTrue case6SourceBlock4KeysPart0Item2 (case6BoolAndTrue case6SourceBlock4KeysPart0Item3 rfl))))

theorem case6SourceBlock4RowsPart1Item0 : case6RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart1Item0 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock4RowsPart1Item1 : case6RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart1Item1 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock4RowsPart1Item2 : case6RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart1Item2 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock4RowsPart1Item3 : case6RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart1Item3 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock4RowsPart1 : case6RowsForBlock4Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part1, List.all_cons, List.all_nil, case6SourceBlock4RowsPart1Item0, case6SourceBlock4RowsPart1Item1, case6SourceBlock4RowsPart1Item2, case6SourceBlock4RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart1 :
    case6RowsForBlock4Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart1Item0 (case6BoolAndTrue case6SourceBlock4KeysPart1Item1 (case6BoolAndTrue case6SourceBlock4KeysPart1Item2 (case6BoolAndTrue case6SourceBlock4KeysPart1Item3 rfl))))

private theorem case6SourceBlock4RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry77.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry85.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry98.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry68.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart2Item0 : case6RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart2Item0 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock4RowsPart2Item1 : case6RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart2Item1 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock4RowsPart2Item2 : case6RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart2Item2 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock4RowsPart2Item3 : case6RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry98 case6BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart2Item3 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey) case6BEntry98 case6BEntryMem98 (by decide))

theorem case6SourceBlock4RowsPart2 : case6RowsForBlock4Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part2, List.all_cons, List.all_nil, case6SourceBlock4RowsPart2Item0, case6SourceBlock4RowsPart2Item1, case6SourceBlock4RowsPart2Item2, case6SourceBlock4RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart2 :
    case6RowsForBlock4Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart2Item0 (case6BoolAndTrue case6SourceBlock4KeysPart2Item1 (case6BoolAndTrue case6SourceBlock4KeysPart2Item2 (case6BoolAndTrue case6SourceBlock4KeysPart2Item3 rfl))))

theorem case6SourceBlock4RowsPart3Item0 : case6RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart3Item0 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock4RowsPart3Item1 : case6RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart3Item1 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock4RowsPart3Item2 : case6RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart3Item2 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock4RowsPart3Item3 : case6RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart3Item3 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock4RowsPart3 : case6RowsForBlock4Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part3, List.all_cons, List.all_nil, case6SourceBlock4RowsPart3Item0, case6SourceBlock4RowsPart3Item1, case6SourceBlock4RowsPart3Item2, case6SourceBlock4RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart3 :
    case6RowsForBlock4Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart3Item0 (case6BoolAndTrue case6SourceBlock4KeysPart3Item1 (case6BoolAndTrue case6SourceBlock4KeysPart3Item2 (case6BoolAndTrue case6SourceBlock4KeysPart3Item3 rfl))))

private theorem case6SourceBlock4RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry78.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry86.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry99.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry70.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry79.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart4Item0 : case6RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart4Item0 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock4RowsPart4Item1 : case6RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart4Item1 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock4RowsPart4Item2 : case6RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart4Item2 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock4RowsPart4Item3 : case6RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry99 case6BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart4Item3 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey) case6BEntry99 case6BEntryMem99 (by decide))

theorem case6SourceBlock4RowsPart4 : case6RowsForBlock4Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part4, List.all_cons, List.all_nil, case6SourceBlock4RowsPart4Item0, case6SourceBlock4RowsPart4Item1, case6SourceBlock4RowsPart4Item2, case6SourceBlock4RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart4 :
    case6RowsForBlock4Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart4Item0 (case6BoolAndTrue case6SourceBlock4KeysPart4Item1 (case6BoolAndTrue case6SourceBlock4KeysPart4Item2 (case6BoolAndTrue case6SourceBlock4KeysPart4Item3 rfl))))

theorem case6SourceBlock4RowsPart5Item0 : case6RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart5Item0 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock4RowsPart5Item1 : case6RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart5Item1 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock4RowsPart5Item2 : case6RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart5Item2 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock4RowsPart5Item3 : case6RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart5Item3 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock4RowsPart5 : case6RowsForBlock4Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part5, List.all_cons, List.all_nil, case6SourceBlock4RowsPart5Item0, case6SourceBlock4RowsPart5Item1, case6SourceBlock4RowsPart5Item2, case6SourceBlock4RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart5 :
    case6RowsForBlock4Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart5Item0 (case6BoolAndTrue case6SourceBlock4KeysPart5Item1 (case6BoolAndTrue case6SourceBlock4KeysPart5Item2 (case6BoolAndTrue case6SourceBlock4KeysPart5Item3 rfl))))

private theorem case6SourceBlock4RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry87.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry100.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry80.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry88.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry101.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry89.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry102.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart6Item0 : case6RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart6Item0 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock4RowsPart6Item1 : case6RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry100 case6BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart6Item1 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey) case6BEntry100 case6BEntryMem100 (by decide))

theorem case6SourceBlock4RowsPart6Item2 : case6RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart6Item2 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock4RowsPart6Item3 : case6RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart6Item3 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock4RowsPart6 : case6RowsForBlock4Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part6, List.all_cons, List.all_nil, case6SourceBlock4RowsPart6Item0, case6SourceBlock4RowsPart6Item1, case6SourceBlock4RowsPart6Item2, case6SourceBlock4RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart6 :
    case6RowsForBlock4Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart6Item0 (case6BoolAndTrue case6SourceBlock4KeysPart6Item1 (case6BoolAndTrue case6SourceBlock4KeysPart6Item2 (case6BoolAndTrue case6SourceBlock4KeysPart6Item3 rfl))))

theorem case6SourceBlock4RowsPart7Item0 : case6RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart7Item0 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock4RowsPart7Item1 : case6RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry101 case6BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart7Item1 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey) case6BEntry101 case6BEntryMem101 (by decide))

theorem case6SourceBlock4RowsPart7Item2 : case6RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart7Item2 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock4RowsPart7Item3 : case6RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry102 case6BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart7Item3 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey) case6BEntry102 case6BEntryMem102 (by decide))

theorem case6SourceBlock4RowsPart7 : case6RowsForBlock4Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part7, List.all_cons, List.all_nil, case6SourceBlock4RowsPart7Item0, case6SourceBlock4RowsPart7Item1, case6SourceBlock4RowsPart7Item2, case6SourceBlock4RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart7 :
    case6RowsForBlock4Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart7Item0 (case6BoolAndTrue case6SourceBlock4KeysPart7Item1 (case6BoolAndTrue case6SourceBlock4KeysPart7Item2 (case6BoolAndTrue case6SourceBlock4KeysPart7Item3 rfl))))

private theorem case6SourceBlock4RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry81.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry82.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry90.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry91.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry103.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry104.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry83.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart8Item0 : case6RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart8Item0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock4RowsPart8Item1 : case6RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart8Item1 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock4RowsPart8Item2 : case6RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart8Item2 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock4RowsPart8Item3 : case6RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart8Item3 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock4RowsPart8 : case6RowsForBlock4Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part8, List.all_cons, List.all_nil, case6SourceBlock4RowsPart8Item0, case6SourceBlock4RowsPart8Item1, case6SourceBlock4RowsPart8Item2, case6SourceBlock4RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart8 :
    case6RowsForBlock4Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart8Item0 (case6BoolAndTrue case6SourceBlock4KeysPart8Item1 (case6BoolAndTrue case6SourceBlock4KeysPart8Item2 (case6BoolAndTrue case6SourceBlock4KeysPart8Item3 rfl))))

theorem case6SourceBlock4RowsPart9Item0 : case6RowOk ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart9Item0 : decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock4RowsPart9Item1 : case6RowOk ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart9Item1 : decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103 (by decide))

theorem case6SourceBlock4RowsPart9Item2 : case6RowOk ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry104 case6BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart9Item2 : decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey) case6BEntry104 case6BEntryMem104 (by decide))

theorem case6SourceBlock4RowsPart9Item3 : case6RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart9Item3 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock4RowsPart9 : case6RowsForBlock4Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part9, List.all_cons, List.all_nil, case6SourceBlock4RowsPart9Item0, case6SourceBlock4RowsPart9Item1, case6SourceBlock4RowsPart9Item2, case6SourceBlock4RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart9 :
    case6RowsForBlock4Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart9Item0 (case6BoolAndTrue case6SourceBlock4KeysPart9Item1 (case6BoolAndTrue case6SourceBlock4KeysPart9Item2 (case6BoolAndTrue case6SourceBlock4KeysPart9Item3 rfl))))

private theorem case6SourceBlock4RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry92.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry93.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry105.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry106.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry94.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry107.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry108.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry109.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart10Item0 : case6RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart10Item0 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock4RowsPart10Item1 : case6RowOk ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart10Item1 : decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock4RowsPart10Item2 : case6RowOk ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart10Item2 : decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105 (by decide))

theorem case6SourceBlock4RowsPart10Item3 : case6RowOk ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry106 case6BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart10Item3 : decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey) case6BEntry106 case6BEntryMem106 (by decide))

theorem case6SourceBlock4RowsPart10 : case6RowsForBlock4Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part10, List.all_cons, List.all_nil, case6SourceBlock4RowsPart10Item0, case6SourceBlock4RowsPart10Item1, case6SourceBlock4RowsPart10Item2, case6SourceBlock4RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart10 :
    case6RowsForBlock4Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart10Item0 (case6BoolAndTrue case6SourceBlock4KeysPart10Item1 (case6BoolAndTrue case6SourceBlock4KeysPart10Item2 (case6BoolAndTrue case6SourceBlock4KeysPart10Item3 rfl))))

theorem case6SourceBlock4RowsPart11Item0 : case6RowOk ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart11Item0 : decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock4RowsPart11Item1 : case6RowOk ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart11Item1 : decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107 (by decide))

theorem case6SourceBlock4RowsPart11Item2 : case6RowOk ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry108 case6BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart11Item2 : decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey) case6BEntry108 case6BEntryMem108 (by decide))

theorem case6SourceBlock4RowsPart11Item3 : case6RowOk ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry109 case6BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart11Item3 : decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey) case6BEntry109 case6BEntryMem109 (by decide))

theorem case6SourceBlock4RowsPart11 : case6RowsForBlock4Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part11, List.all_cons, List.all_nil, case6SourceBlock4RowsPart11Item0, case6SourceBlock4RowsPart11Item1, case6SourceBlock4RowsPart11Item2, case6SourceBlock4RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart11 :
    case6RowsForBlock4Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart11Item0 (case6BoolAndTrue case6SourceBlock4KeysPart11Item1 (case6BoolAndTrue case6SourceBlock4KeysPart11Item2 (case6BoolAndTrue case6SourceBlock4KeysPart11Item3 rfl))))

private theorem case6SourceBlock4RowsPart12Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry95.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry110.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry111.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry112.2))) && (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry113.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry114.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry115.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry76.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart12Item0 : case6RowOk ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).1).1).1)
theorem case6SourceBlock4KeysPart12Item0 : decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock4RowsPart12Item1 : case6RowOk ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).1).1).2)
theorem case6SourceBlock4KeysPart12Item1 : decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110 (by decide))

theorem case6SourceBlock4RowsPart12Item2 : case6RowOk ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).1).2).1)
theorem case6SourceBlock4KeysPart12Item2 : decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111 (by decide))

theorem case6SourceBlock4RowsPart12Item3 : case6RowOk ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry112 case6BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).1).2).2)
theorem case6SourceBlock4KeysPart12Item3 : decide (((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey) case6BEntry112 case6BEntryMem112 (by decide))

theorem case6SourceBlock4RowsPart12 : case6RowsForBlock4Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part12, List.all_cons, List.all_nil, case6SourceBlock4RowsPart12Item0, case6SourceBlock4RowsPart12Item1, case6SourceBlock4RowsPart12Item2, case6SourceBlock4RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart12 :
    case6RowsForBlock4Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart12Item0 (case6BoolAndTrue case6SourceBlock4KeysPart12Item1 (case6BoolAndTrue case6SourceBlock4KeysPart12Item2 (case6BoolAndTrue case6SourceBlock4KeysPart12Item3 rfl))))

theorem case6SourceBlock4RowsPart13Item0 : case6RowOk ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).2).1).1)
theorem case6SourceBlock4KeysPart13Item0 : decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113 (by decide))

theorem case6SourceBlock4RowsPart13Item1 : case6RowOk ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry114 case6BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).2).1).2)
theorem case6SourceBlock4KeysPart13Item1 : decide (((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey) case6BEntry114 case6BEntryMem114 (by decide))

theorem case6SourceBlock4RowsPart13Item2 : case6RowOk ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry115 case6BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart13Item2 : decide (((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey) case6BEntry115 case6BEntryMem115 (by decide))

theorem case6SourceBlock4RowsPart13Item3 : case6RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart12Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart13Item3 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock4RowsPart13 : case6RowsForBlock4Part13.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part13, List.all_cons, List.all_nil, case6SourceBlock4RowsPart13Item0, case6SourceBlock4RowsPart13Item1, case6SourceBlock4RowsPart13Item2, case6SourceBlock4RowsPart13Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart13 :
    case6RowsForBlock4Part13.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,3,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,1,4,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart13Item0 (case6BoolAndTrue case6SourceBlock4KeysPart13Item1 (case6BoolAndTrue case6SourceBlock4KeysPart13Item2 (case6BoolAndTrue case6SourceBlock4KeysPart13Item3 rfl))))

private theorem case6SourceBlock4RowsPart14Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry84.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry96.2)) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry116.2) && ((sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry97.2) && (sparseRow (case6LookupBlock case6BlockCache 4) case6BEntry117.2)))) = true := by decide +kernel

theorem case6SourceBlock4RowsPart14Item0 : case6RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart14Item0_batch).1).1)
theorem case6SourceBlock4KeysPart14Item0 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock4RowsPart14Item1 : case6RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart14Item0_batch).1).2)
theorem case6SourceBlock4KeysPart14Item1 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry96 case6BEntryMem96 (by decide))

theorem case6SourceBlock4RowsPart14Item2 : case6RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry116 case6BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart14Item0_batch).2).1)
theorem case6SourceBlock4KeysPart14Item2 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry116 case6BEntryMem116 (by decide))

theorem case6SourceBlock4RowsPart14Item3 : case6RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart14Item0_batch).2).2).1)
theorem case6SourceBlock4KeysPart14Item3 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry97 case6BEntryMem97 (by decide))

theorem case6SourceBlock4RowsPart14 : case6RowsForBlock4Part14.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part14, List.all_cons, List.all_nil, case6SourceBlock4RowsPart14Item0, case6SourceBlock4RowsPart14Item1, case6SourceBlock4RowsPart14Item2, case6SourceBlock4RowsPart14Item3, Bool.true_and]

theorem case6SourceBlock4KeysPart14 :
    case6RowsForBlock4Part14.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart14Item0 (case6BoolAndTrue case6SourceBlock4KeysPart14Item1 (case6BoolAndTrue case6SourceBlock4KeysPart14Item2 (case6BoolAndTrue case6SourceBlock4KeysPart14Item3 rfl))))

theorem case6SourceBlock4RowsPart15Item0 : case6RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry117 case6BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock4RowsPart14Item0_batch).2).2).2)
theorem case6SourceBlock4KeysPart15Item0 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry117 case6BEntryMem117 (by decide))

theorem case6SourceBlock4RowsPart15 : case6RowsForBlock4Part15.all case6RowOk = true := by
  simp only [case6RowsForBlock4Part15, List.all_cons, List.all_nil, case6SourceBlock4RowsPart15Item0, Bool.true_and]

theorem case6SourceBlock4KeysPart15 :
    case6RowsForBlock4Part15.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock4KeysPart15Item0 rfl)

theorem case6SourceBlock4Rows :
    case6RangeCheck case6ActualBlockRowsOK 4 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock4.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock4RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock4RowsPart0 p hp

theorem case6SourceBlock4Keys :
    case6RangeCheck case6ActualBlockKeysOK 4 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock4KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock4KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock5Enum :
    case6RangeCheck case6RowBlockCheck 5 1 = true :=
  case6BoundedRows_check 5 (by decide +kernel)

private theorem case6SourceBlock5RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry7.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart0Item0 : case6RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart0Item0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock5RowsPart0Item1 : case6RowOk ((5,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart0Item1 : decide (((5,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock5RowsPart0Item2 : case6RowOk ((5,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart0Item2 : decide (((5,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock5RowsPart0Item3 : case6RowOk ((5,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart0Item3 : decide (((5,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock5RowsPart0 : case6RowsForBlock5Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part0, List.all_cons, List.all_nil, case6SourceBlock5RowsPart0Item0, case6SourceBlock5RowsPart0Item1, case6SourceBlock5RowsPart0Item2, case6SourceBlock5RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart0 :
    case6RowsForBlock5Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart0Item0 (case6BoolAndTrue case6SourceBlock5KeysPart0Item1 (case6BoolAndTrue case6SourceBlock5KeysPart0Item2 (case6BoolAndTrue case6SourceBlock5KeysPart0Item3 rfl))))

theorem case6SourceBlock5RowsPart1Item0 : case6RowOk ((5,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart1Item0 : decide (((5,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock5RowsPart1Item1 : case6RowOk ((5,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart1Item1 : decide (((5,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock5RowsPart1Item2 : case6RowOk ((5,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart1Item2 : decide (((5,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock5RowsPart1Item3 : case6RowOk ((5,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart1Item3 : decide (((5,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock5RowsPart1 : case6RowsForBlock5Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part1, List.all_cons, List.all_nil, case6SourceBlock5RowsPart1Item0, case6SourceBlock5RowsPart1Item1, case6SourceBlock5RowsPart1Item2, case6SourceBlock5RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart1 :
    case6RowsForBlock5Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart1Item0 (case6BoolAndTrue case6SourceBlock5KeysPart1Item1 (case6BoolAndTrue case6SourceBlock5KeysPart1Item2 (case6BoolAndTrue case6SourceBlock5KeysPart1Item3 rfl))))

private theorem case6SourceBlock5RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry8.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry10.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry12.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry13.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry14.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry15.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry16.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart2Item0 : case6RowOk ((5,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart2Item0 : decide (((5,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry8 case6BEntryMem8 (by decide))

theorem case6SourceBlock5RowsPart2Item1 : case6RowOk ((5,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart2Item1 : decide (((5,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock5RowsPart2Item2 : case6RowOk ((5,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart2Item2 : decide (((5,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock5RowsPart2Item3 : case6RowOk ((5,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart2Item3 : decide (((5,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock5RowsPart2 : case6RowsForBlock5Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part2, List.all_cons, List.all_nil, case6SourceBlock5RowsPart2Item0, case6SourceBlock5RowsPart2Item1, case6SourceBlock5RowsPart2Item2, case6SourceBlock5RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart2 :
    case6RowsForBlock5Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart2Item0 (case6BoolAndTrue case6SourceBlock5KeysPart2Item1 (case6BoolAndTrue case6SourceBlock5KeysPart2Item2 (case6BoolAndTrue case6SourceBlock5KeysPart2Item3 rfl))))

theorem case6SourceBlock5RowsPart3Item0 : case6RowOk ((5,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart3Item0 : decide (((5,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock5RowsPart3Item1 : case6RowOk ((5,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart3Item1 : decide (((5,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock5RowsPart3Item2 : case6RowOk ((5,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart3Item2 : decide (((5,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock5RowsPart3Item3 : case6RowOk ((5,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart3Item3 : decide (((5,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry16 case6BEntryMem16 (by decide))

theorem case6SourceBlock5RowsPart3 : case6RowsForBlock5Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part3, List.all_cons, List.all_nil, case6SourceBlock5RowsPart3Item0, case6SourceBlock5RowsPart3Item1, case6SourceBlock5RowsPart3Item2, case6SourceBlock5RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart3 :
    case6RowsForBlock5Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart3Item0 (case6BoolAndTrue case6SourceBlock5KeysPart3Item1 (case6BoolAndTrue case6SourceBlock5KeysPart3Item2 (case6BoolAndTrue case6SourceBlock5KeysPart3Item3 rfl))))

private theorem case6SourceBlock5RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry19.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry21.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry22.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry24.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry25.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry26.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart4Item0 : case6RowOk ((5,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart4Item0 : decide (((5,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock5RowsPart4Item1 : case6RowOk ((5,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart4Item1 : decide (((5,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock5RowsPart4Item2 : case6RowOk ((5,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart4Item2 : decide (((5,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock5RowsPart4Item3 : case6RowOk ((5,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart4Item3 : decide (((5,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock5RowsPart4 : case6RowsForBlock5Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part4, List.all_cons, List.all_nil, case6SourceBlock5RowsPart4Item0, case6SourceBlock5RowsPart4Item1, case6SourceBlock5RowsPart4Item2, case6SourceBlock5RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart4 :
    case6RowsForBlock5Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart4Item0 (case6BoolAndTrue case6SourceBlock5KeysPart4Item1 (case6BoolAndTrue case6SourceBlock5KeysPart4Item2 (case6BoolAndTrue case6SourceBlock5KeysPart4Item3 rfl))))

theorem case6SourceBlock5RowsPart5Item0 : case6RowOk ((5,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart5Item0 : decide (((5,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry22 case6BEntryMem22 (by decide))

theorem case6SourceBlock5RowsPart5Item1 : case6RowOk ((5,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart5Item1 : decide (((5,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock5RowsPart5Item2 : case6RowOk ((5,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart5Item2 : decide (((5,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock5RowsPart5Item3 : case6RowOk ((5,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart5Item3 : decide (((5,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry26 case6BEntryMem26 (by decide))

theorem case6SourceBlock5RowsPart5 : case6RowsForBlock5Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part5, List.all_cons, List.all_nil, case6SourceBlock5RowsPart5Item0, case6SourceBlock5RowsPart5Item1, case6SourceBlock5RowsPart5Item2, case6SourceBlock5RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart5 :
    case6RowsForBlock5Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart5Item0 (case6BoolAndTrue case6SourceBlock5KeysPart5Item1 (case6BoolAndTrue case6SourceBlock5KeysPart5Item2 (case6BoolAndTrue case6SourceBlock5KeysPart5Item3 rfl))))

private theorem case6SourceBlock5RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry28.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry30.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry31.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry32.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry33.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry34.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry35.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry37.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart6Item0 : case6RowOk ((5,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart6Item0 : decide (((5,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry28 case6BEntryMem28 (by decide))

theorem case6SourceBlock5RowsPart6Item1 : case6RowOk ((5,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart6Item1 : decide (((5,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock5RowsPart6Item2 : case6RowOk ((5,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart6Item2 : decide (((5,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock5RowsPart6Item3 : case6RowOk ((5,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart6Item3 : decide (((5,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock5RowsPart6 : case6RowsForBlock5Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part6, List.all_cons, List.all_nil, case6SourceBlock5RowsPart6Item0, case6SourceBlock5RowsPart6Item1, case6SourceBlock5RowsPart6Item2, case6SourceBlock5RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart6 :
    case6RowsForBlock5Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart6Item0 (case6BoolAndTrue case6SourceBlock5KeysPart6Item1 (case6BoolAndTrue case6SourceBlock5KeysPart6Item2 (case6BoolAndTrue case6SourceBlock5KeysPart6Item3 rfl))))

theorem case6SourceBlock5RowsPart7Item0 : case6RowOk ((5,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart7Item0 : decide (((5,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33 (by decide))

theorem case6SourceBlock5RowsPart7Item1 : case6RowOk ((5,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart7Item1 : decide (((5,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34 (by decide))

theorem case6SourceBlock5RowsPart7Item2 : case6RowOk ((5,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart7Item2 : decide (((5,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry35 case6BEntryMem35 (by decide))

theorem case6SourceBlock5RowsPart7Item3 : case6RowOk ((5,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart7Item3 : decide (((5,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock5RowsPart7 : case6RowsForBlock5Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part7, List.all_cons, List.all_nil, case6SourceBlock5RowsPart7Item0, case6SourceBlock5RowsPart7Item1, case6SourceBlock5RowsPart7Item2, case6SourceBlock5RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart7 :
    case6RowsForBlock5Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart7Item0 (case6BoolAndTrue case6SourceBlock5KeysPart7Item1 (case6BoolAndTrue case6SourceBlock5KeysPart7Item2 (case6BoolAndTrue case6SourceBlock5KeysPart7Item3 rfl))))

private theorem case6SourceBlock5RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry38.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry39.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry40.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry42.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry43.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry46.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry47.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry48.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart8Item0 : case6RowOk ((5,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart8Item0 : decide (((5,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock5RowsPart8Item1 : case6RowOk ((5,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart8Item1 : decide (((5,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39 (by decide))

theorem case6SourceBlock5RowsPart8Item2 : case6RowOk ((5,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart8Item2 : decide (((5,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry40 case6BEntryMem40 (by decide))

theorem case6SourceBlock5RowsPart8Item3 : case6RowOk ((5,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart8Item3 : decide (((5,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42 (by decide))

theorem case6SourceBlock5RowsPart8 : case6RowsForBlock5Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part8, List.all_cons, List.all_nil, case6SourceBlock5RowsPart8Item0, case6SourceBlock5RowsPart8Item1, case6SourceBlock5RowsPart8Item2, case6SourceBlock5RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart8 :
    case6RowsForBlock5Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart8Item0 (case6BoolAndTrue case6SourceBlock5KeysPart8Item1 (case6BoolAndTrue case6SourceBlock5KeysPart8Item2 (case6BoolAndTrue case6SourceBlock5KeysPart8Item3 rfl))))

theorem case6SourceBlock5RowsPart9Item0 : case6RowOk ((5,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart9Item0 : decide (((5,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry43 case6BEntryMem43 (by decide))

theorem case6SourceBlock5RowsPart9Item1 : case6RowOk ((5,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart9Item1 : decide (((5,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock5RowsPart9Item2 : case6RowOk ((5,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart9Item2 : decide (((5,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47 (by decide))

theorem case6SourceBlock5RowsPart9Item3 : case6RowOk ((5,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart9Item3 : decide (((5,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry48 case6BEntryMem48 (by decide))

theorem case6SourceBlock5RowsPart9 : case6RowsForBlock5Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part9, List.all_cons, List.all_nil, case6SourceBlock5RowsPart9Item0, case6SourceBlock5RowsPart9Item1, case6SourceBlock5RowsPart9Item2, case6SourceBlock5RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart9 :
    case6RowsForBlock5Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart9Item0 (case6BoolAndTrue case6SourceBlock5KeysPart9Item1 (case6BoolAndTrue case6SourceBlock5KeysPart9Item2 (case6BoolAndTrue case6SourceBlock5KeysPart9Item3 rfl))))

private theorem case6SourceBlock5RowsPart10Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry50.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry53.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry54.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry59.2))) && (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry61.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry63.2)))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart10Item0 : case6RowOk ((5,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).1).1).1)
theorem case6SourceBlock5KeysPart10Item0 : decide (((5,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry50 case6BEntryMem50 (by decide))

theorem case6SourceBlock5RowsPart10Item1 : case6RowOk ((5,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).1).1).2)
theorem case6SourceBlock5KeysPart10Item1 : decide (((5,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry53 case6BEntryMem53 (by decide))

theorem case6SourceBlock5RowsPart10Item2 : case6RowOk ((5,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).1).2).1)
theorem case6SourceBlock5KeysPart10Item2 : decide (((5,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry54 case6BEntryMem54 (by decide))

theorem case6SourceBlock5RowsPart10Item3 : case6RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).1).2).2)
theorem case6SourceBlock5KeysPart10Item3 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock5RowsPart10 : case6RowsForBlock5Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part10, List.all_cons, List.all_nil, case6SourceBlock5RowsPart10Item0, case6SourceBlock5RowsPart10Item1, case6SourceBlock5RowsPart10Item2, case6SourceBlock5RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart10 :
    case6RowsForBlock5Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,0,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,0,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart10Item0 (case6BoolAndTrue case6SourceBlock5KeysPart10Item1 (case6BoolAndTrue case6SourceBlock5KeysPart10Item2 (case6BoolAndTrue case6SourceBlock5KeysPart10Item3 rfl))))

theorem case6SourceBlock5RowsPart11Item0 : case6RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).2).1).1)
theorem case6SourceBlock5KeysPart11Item0 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock5RowsPart11Item1 : case6RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).2).1).2)
theorem case6SourceBlock5KeysPart11Item1 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock5RowsPart11Item2 : case6RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).2).2).1)
theorem case6SourceBlock5KeysPart11Item2 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock5RowsPart11Item3 : case6RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart10Item0_batch).2).2).2)
theorem case6SourceBlock5KeysPart11Item3 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock5RowsPart11 : case6RowsForBlock5Part11.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part11, List.all_cons, List.all_nil, case6SourceBlock5RowsPart11Item0, case6SourceBlock5RowsPart11Item1, case6SourceBlock5RowsPart11Item2, case6SourceBlock5RowsPart11Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart11 :
    case6RowsForBlock5Part11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart11Item0 (case6BoolAndTrue case6SourceBlock5KeysPart11Item1 (case6BoolAndTrue case6SourceBlock5KeysPart11Item2 (case6BoolAndTrue case6SourceBlock5KeysPart11Item3 rfl))))

private theorem case6SourceBlock5RowsPart12Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 5) case6BEntry69.2))) = true := by decide +kernel

theorem case6SourceBlock5RowsPart12Item0 : case6RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart12Item0_batch).1).1)
theorem case6SourceBlock5KeysPart12Item0 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock5RowsPart12Item1 : case6RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart12Item0_batch).1).2)
theorem case6SourceBlock5KeysPart12Item1 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock5RowsPart12Item2 : case6RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart12Item0_batch).2).1)
theorem case6SourceBlock5KeysPart12Item2 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock5RowsPart12Item3 : case6RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock5RowsPart12Item0_batch).2).2)
theorem case6SourceBlock5KeysPart12Item3 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock5RowsPart12 : case6RowsForBlock5Part12.all case6RowOk = true := by
  simp only [case6RowsForBlock5Part12, List.all_cons, List.all_nil, case6SourceBlock5RowsPart12Item0, case6SourceBlock5RowsPart12Item1, case6SourceBlock5RowsPart12Item2, case6SourceBlock5RowsPart12Item3, Bool.true_and]

theorem case6SourceBlock5KeysPart12 :
    case6RowsForBlock5Part12.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock5KeysPart12Item0 (case6BoolAndTrue case6SourceBlock5KeysPart12Item1 (case6BoolAndTrue case6SourceBlock5KeysPart12Item2 (case6BoolAndTrue case6SourceBlock5KeysPart12Item3 rfl))))

theorem case6SourceBlock5Rows :
    case6RangeCheck case6ActualBlockRowsOK 5 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock5.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock5RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock5RowsPart0 p hp

theorem case6SourceBlock5Keys :
    case6RangeCheck case6ActualBlockKeysOK 5 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock5 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock5KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock5KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
