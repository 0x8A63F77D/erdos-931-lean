module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock0Enum :
    case5RangeCheck case5RowBlockCheck 0 1 = true :=
  case5BoundedRows_check 0 (by decide +kernel)

private theorem case5SourceBlock0RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart0Item0 : case5RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart0Item0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock0RowsPart0Item1 : case5RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart0Item1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock0RowsPart0Item2 : case5RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart0Item2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock0RowsPart0Item3 : case5RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart0Item3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock0RowsPart0 : case5RowsForBlock0Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part0, List.all_cons, List.all_nil, case5SourceBlock0RowsPart0Item0, case5SourceBlock0RowsPart0Item1, case5SourceBlock0RowsPart0Item2, case5SourceBlock0RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart0 :
    case5RowsForBlock0Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart0Item0 (case5BoolAndTrue case5SourceBlock0KeysPart0Item1 (case5BoolAndTrue case5SourceBlock0KeysPart0Item2 (case5BoolAndTrue case5SourceBlock0KeysPart0Item3 rfl))))

theorem case5SourceBlock0RowsPart1Item0 : case5RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart1Item0 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock0RowsPart1Item1 : case5RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart1Item1 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock0RowsPart1Item2 : case5RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart1Item2 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock0RowsPart1Item3 : case5RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart1Item3 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock0RowsPart1 : case5RowsForBlock0Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part1, List.all_cons, List.all_nil, case5SourceBlock0RowsPart1Item0, case5SourceBlock0RowsPart1Item1, case5SourceBlock0RowsPart1Item2, case5SourceBlock0RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart1 :
    case5RowsForBlock0Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart1Item0 (case5BoolAndTrue case5SourceBlock0KeysPart1Item1 (case5BoolAndTrue case5SourceBlock0KeysPart1Item2 (case5BoolAndTrue case5SourceBlock0KeysPart1Item3 rfl))))

private theorem case5SourceBlock0RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry8.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry9.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry10.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry11.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry13.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry15.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart2Item0 : case5RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart2Item0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8 (by decide))

theorem case5SourceBlock0RowsPart2Item1 : case5RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry9 case5BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart2Item1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry9 case5BEntryMem9 (by decide))

theorem case5SourceBlock0RowsPart2Item2 : case5RowOk ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry10 case5BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart2Item2 : decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry10 case5BEntryMem10 (by decide))

theorem case5SourceBlock0RowsPart2Item3 : case5RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart2Item3 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock0RowsPart2 : case5RowsForBlock0Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part2, List.all_cons, List.all_nil, case5SourceBlock0RowsPart2Item0, case5SourceBlock0RowsPart2Item1, case5SourceBlock0RowsPart2Item2, case5SourceBlock0RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart2 :
    case5RowsForBlock0Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart2Item0 (case5BoolAndTrue case5SourceBlock0KeysPart2Item1 (case5BoolAndTrue case5SourceBlock0KeysPart2Item2 (case5BoolAndTrue case5SourceBlock0KeysPart2Item3 rfl))))

theorem case5SourceBlock0RowsPart3Item0 : case5RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart3Item0 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock0RowsPart3Item1 : case5RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart3Item1 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock0RowsPart3Item2 : case5RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart3Item2 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock0RowsPart3Item3 : case5RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart3Item3 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock0RowsPart3 : case5RowsForBlock0Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part3, List.all_cons, List.all_nil, case5SourceBlock0RowsPart3Item0, case5SourceBlock0RowsPart3Item1, case5SourceBlock0RowsPart3Item2, case5SourceBlock0RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart3 :
    case5RowsForBlock0Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart3Item0 (case5BoolAndTrue case5SourceBlock0KeysPart3Item1 (case5BoolAndTrue case5SourceBlock0KeysPart3Item2 (case5BoolAndTrue case5SourceBlock0KeysPart3Item3 rfl))))

private theorem case5SourceBlock0RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry16.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry17.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry18.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry19.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry23.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart4Item0 : case5RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart4Item0 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock0RowsPart4Item1 : case5RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart4Item1 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17 (by decide))

theorem case5SourceBlock0RowsPart4Item2 : case5RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry18 case5BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart4Item2 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry18 case5BEntryMem18 (by decide))

theorem case5SourceBlock0RowsPart4Item3 : case5RowOk ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry19 case5BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart4Item3 : decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry19 case5BEntryMem19 (by decide))

theorem case5SourceBlock0RowsPart4 : case5RowsForBlock0Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part4, List.all_cons, List.all_nil, case5SourceBlock0RowsPart4Item0, case5SourceBlock0RowsPart4Item1, case5SourceBlock0RowsPart4Item2, case5SourceBlock0RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart4 :
    case5RowsForBlock0Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart4Item0 (case5BoolAndTrue case5SourceBlock0KeysPart4Item1 (case5BoolAndTrue case5SourceBlock0KeysPart4Item2 (case5BoolAndTrue case5SourceBlock0KeysPart4Item3 rfl))))

theorem case5SourceBlock0RowsPart5Item0 : case5RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart5Item0 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock0RowsPart5Item1 : case5RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart5Item1 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock0RowsPart5Item2 : case5RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart5Item2 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock0RowsPart5Item3 : case5RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart5Item3 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock0RowsPart5 : case5RowsForBlock0Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part5, List.all_cons, List.all_nil, case5SourceBlock0RowsPart5Item0, case5SourceBlock0RowsPart5Item1, case5SourceBlock0RowsPart5Item2, case5SourceBlock0RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart5 :
    case5RowsForBlock0Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart5Item0 (case5BoolAndTrue case5SourceBlock0KeysPart5Item1 (case5BoolAndTrue case5SourceBlock0KeysPart5Item2 (case5BoolAndTrue case5SourceBlock0KeysPart5Item3 rfl))))

private theorem case5SourceBlock0RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry24.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry25.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry26.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry27.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry28.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry29.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry30.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry31.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart6Item0 : case5RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart6Item0 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24 (by decide))

theorem case5SourceBlock0RowsPart6Item1 : case5RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry25 case5BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart6Item1 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry25 case5BEntryMem25 (by decide))

theorem case5SourceBlock0RowsPart6Item2 : case5RowOk ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry26 case5BEntryMem26
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart6Item2 : decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry26 case5BEntryMem26 (by decide))

theorem case5SourceBlock0RowsPart6Item3 : case5RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart6Item3 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock0RowsPart6 : case5RowsForBlock0Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part6, List.all_cons, List.all_nil, case5SourceBlock0RowsPart6Item0, case5SourceBlock0RowsPart6Item1, case5SourceBlock0RowsPart6Item2, case5SourceBlock0RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart6 :
    case5RowsForBlock0Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart6Item0 (case5BoolAndTrue case5SourceBlock0KeysPart6Item1 (case5BoolAndTrue case5SourceBlock0KeysPart6Item2 (case5BoolAndTrue case5SourceBlock0KeysPart6Item3 rfl))))

theorem case5SourceBlock0RowsPart7Item0 : case5RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart7Item0 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock0RowsPart7Item1 : case5RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart7Item1 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29 (by decide))

theorem case5SourceBlock0RowsPart7Item2 : case5RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry30 case5BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart7Item2 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry30 case5BEntryMem30 (by decide))

theorem case5SourceBlock0RowsPart7Item3 : case5RowOk ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry31 case5BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart7Item3 : decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry31 case5BEntryMem31 (by decide))

theorem case5SourceBlock0RowsPart7 : case5RowsForBlock0Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part7, List.all_cons, List.all_nil, case5SourceBlock0RowsPart7Item0, case5SourceBlock0RowsPart7Item1, case5SourceBlock0RowsPart7Item2, case5SourceBlock0RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart7 :
    case5RowsForBlock0Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart7Item0 (case5BoolAndTrue case5SourceBlock0KeysPart7Item1 (case5BoolAndTrue case5SourceBlock0KeysPart7Item2 (case5BoolAndTrue case5SourceBlock0KeysPart7Item3 rfl))))

private theorem case5SourceBlock0RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry32.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry33.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry34.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry35.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry39.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart8Item0 : case5RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart8Item0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32 (by decide))

theorem case5SourceBlock0RowsPart8Item1 : case5RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry33 case5BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart8Item1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry33 case5BEntryMem33 (by decide))

theorem case5SourceBlock0RowsPart8Item2 : case5RowOk ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry34 case5BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart8Item2 : decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry34 case5BEntryMem34 (by decide))

theorem case5SourceBlock0RowsPart8Item3 : case5RowOk ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry35 case5BEntryMem35
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart8Item3 : decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry35 case5BEntryMem35 (by decide))

theorem case5SourceBlock0RowsPart8 : case5RowsForBlock0Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part8, List.all_cons, List.all_nil, case5SourceBlock0RowsPart8Item0, case5SourceBlock0RowsPart8Item1, case5SourceBlock0RowsPart8Item2, case5SourceBlock0RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart8 :
    case5RowsForBlock0Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart8Item0 (case5BoolAndTrue case5SourceBlock0KeysPart8Item1 (case5BoolAndTrue case5SourceBlock0KeysPart8Item2 (case5BoolAndTrue case5SourceBlock0KeysPart8Item3 rfl))))

theorem case5SourceBlock0RowsPart9Item0 : case5RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart9Item0 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock0RowsPart9Item1 : case5RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart9Item1 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock0RowsPart9Item2 : case5RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart9Item2 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock0RowsPart9Item3 : case5RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart9Item3 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock0RowsPart9 : case5RowsForBlock0Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part9, List.all_cons, List.all_nil, case5SourceBlock0RowsPart9Item0, case5SourceBlock0RowsPart9Item1, case5SourceBlock0RowsPart9Item2, case5SourceBlock0RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart9 :
    case5RowsForBlock0Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart9Item0 (case5BoolAndTrue case5SourceBlock0KeysPart9Item1 (case5BoolAndTrue case5SourceBlock0KeysPart9Item2 (case5BoolAndTrue case5SourceBlock0KeysPart9Item3 rfl))))

private theorem case5SourceBlock0RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry40.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry41.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry42.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry43.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry44.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry45.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry46.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry47.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart10Item0 : case5RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart10Item0 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40 (by decide))

theorem case5SourceBlock0RowsPart10Item1 : case5RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart10Item1 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41 (by decide))

theorem case5SourceBlock0RowsPart10Item2 : case5RowOk ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry42 case5BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart10Item2 : decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry42 case5BEntryMem42 (by decide))

theorem case5SourceBlock0RowsPart10Item3 : case5RowOk ((0,⟨1,0,1,2,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry43 case5BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart10Item3 : decide (((0,⟨1,0,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry43 case5BEntryMem43 (by decide))

theorem case5SourceBlock0RowsPart10 : case5RowsForBlock0Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part10, List.all_cons, List.all_nil, case5SourceBlock0RowsPart10Item0, case5SourceBlock0RowsPart10Item1, case5SourceBlock0RowsPart10Item2, case5SourceBlock0RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart10 :
    case5RowsForBlock0Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart10Item0 (case5BoolAndTrue case5SourceBlock0KeysPart10Item1 (case5BoolAndTrue case5SourceBlock0KeysPart10Item2 (case5BoolAndTrue case5SourceBlock0KeysPart10Item3 rfl))))

theorem case5SourceBlock0RowsPart11Item0 : case5RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart11Item0 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock0RowsPart11Item1 : case5RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart11Item1 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock0RowsPart11Item2 : case5RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart11Item2 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46 (by decide))

theorem case5SourceBlock0RowsPart11Item3 : case5RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart11Item3 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47 (by decide))

theorem case5SourceBlock0RowsPart11 : case5RowsForBlock0Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part11, List.all_cons, List.all_nil, case5SourceBlock0RowsPart11Item0, case5SourceBlock0RowsPart11Item1, case5SourceBlock0RowsPart11Item2, case5SourceBlock0RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart11 :
    case5RowsForBlock0Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart11Item0 (case5BoolAndTrue case5SourceBlock0KeysPart11Item1 (case5BoolAndTrue case5SourceBlock0KeysPart11Item2 (case5BoolAndTrue case5SourceBlock0KeysPart11Item3 rfl))))

private theorem case5SourceBlock0RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry48.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry49.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry50.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry51.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry52.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry53.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry54.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry55.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart12Item0 : case5RowOk ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry48 case5BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart12Item0 : decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry48 case5BEntryMem48 (by decide))

theorem case5SourceBlock0RowsPart12Item1 : case5RowOk ((0,⟨1,0,1,2,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry49 case5BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart12Item1 : decide (((0,⟨1,0,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry49 case5BEntryMem49 (by decide))

theorem case5SourceBlock0RowsPart12Item2 : case5RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart12Item2 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50 (by decide))

theorem case5SourceBlock0RowsPart12Item3 : case5RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart12Item3 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51 (by decide))

theorem case5SourceBlock0RowsPart12 : case5RowsForBlock0Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part12, List.all_cons, List.all_nil, case5SourceBlock0RowsPart12Item0, case5SourceBlock0RowsPart12Item1, case5SourceBlock0RowsPart12Item2, case5SourceBlock0RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart12 :
    case5RowsForBlock0Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart12Item0 (case5BoolAndTrue case5SourceBlock0KeysPart12Item1 (case5BoolAndTrue case5SourceBlock0KeysPart12Item2 (case5BoolAndTrue case5SourceBlock0KeysPart12Item3 rfl))))

theorem case5SourceBlock0RowsPart13Item0 : case5RowOk ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry52 case5BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart13Item0 : decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry52 case5BEntryMem52 (by decide))

theorem case5SourceBlock0RowsPart13Item1 : case5RowOk ((0,⟨1,0,1,2,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry53 case5BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart13Item1 : decide (((0,⟨1,0,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry53 case5BEntryMem53 (by decide))

theorem case5SourceBlock0RowsPart13Item2 : case5RowOk ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry54 case5BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart13Item2 : decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry54 case5BEntryMem54 (by decide))

theorem case5SourceBlock0RowsPart13Item3 : case5RowOk ((0,⟨1,0,1,2,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry55 case5BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart13Item3 : decide (((0,⟨1,0,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry55 case5BEntryMem55 (by decide))

theorem case5SourceBlock0RowsPart13 : case5RowsForBlock0Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part13, List.all_cons, List.all_nil, case5SourceBlock0RowsPart13Item0, case5SourceBlock0RowsPart13Item1, case5SourceBlock0RowsPart13Item2, case5SourceBlock0RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart13 :
    case5RowsForBlock0Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart13Item0 (case5BoolAndTrue case5SourceBlock0KeysPart13Item1 (case5BoolAndTrue case5SourceBlock0KeysPart13Item2 (case5BoolAndTrue case5SourceBlock0KeysPart13Item3 rfl))))

private theorem case5SourceBlock0RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry56.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry57.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry58.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry59.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry60.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry61.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry62.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry63.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart14Item0 : case5RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart14Item0 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56 (by decide))

theorem case5SourceBlock0RowsPart14Item1 : case5RowOk ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart14Item1 : decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57 (by decide))

theorem case5SourceBlock0RowsPart14Item2 : case5RowOk ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart14Item2 : decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58 (by decide))

theorem case5SourceBlock0RowsPart14Item3 : case5RowOk ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry59 case5BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart14Item3 : decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry59 case5BEntryMem59 (by decide))

theorem case5SourceBlock0RowsPart14 : case5RowsForBlock0Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part14, List.all_cons, List.all_nil, case5SourceBlock0RowsPart14Item0, case5SourceBlock0RowsPart14Item1, case5SourceBlock0RowsPart14Item2, case5SourceBlock0RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart14 :
    case5RowsForBlock0Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart14Item0 (case5BoolAndTrue case5SourceBlock0KeysPart14Item1 (case5BoolAndTrue case5SourceBlock0KeysPart14Item2 (case5BoolAndTrue case5SourceBlock0KeysPart14Item3 rfl))))

theorem case5SourceBlock0RowsPart15Item0 : case5RowOk ((0,⟨1,0,1,3,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry60 case5BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart15Item0 : decide (((0,⟨1,0,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry60 case5BEntryMem60 (by decide))

theorem case5SourceBlock0RowsPart15Item1 : case5RowOk ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart15Item1 : decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61 (by decide))

theorem case5SourceBlock0RowsPart15Item2 : case5RowOk ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry62 case5BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart15Item2 : decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry62 case5BEntryMem62 (by decide))

theorem case5SourceBlock0RowsPart15Item3 : case5RowOk ((0,⟨1,0,1,3,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry63 case5BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart15Item3 : decide (((0,⟨1,0,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry63 case5BEntryMem63 (by decide))

theorem case5SourceBlock0RowsPart15 : case5RowsForBlock0Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part15, List.all_cons, List.all_nil, case5SourceBlock0RowsPart15Item0, case5SourceBlock0RowsPart15Item1, case5SourceBlock0RowsPart15Item2, case5SourceBlock0RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart15 :
    case5RowsForBlock0Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart15Item0 (case5BoolAndTrue case5SourceBlock0KeysPart15Item1 (case5BoolAndTrue case5SourceBlock0KeysPart15Item2 (case5BoolAndTrue case5SourceBlock0KeysPart15Item3 rfl))))

private theorem case5SourceBlock0RowsPart16Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry64.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry65.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry66.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry67.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry68.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry69.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry70.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry71.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart16Item0 : case5RowOk ((0,⟨1,0,1,3,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry64 case5BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart16Item0 : decide (((0,⟨1,0,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry64 case5BEntryMem64 (by decide))

theorem case5SourceBlock0RowsPart16Item1 : case5RowOk ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry65 case5BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart16Item1 : decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry65 case5BEntryMem65 (by decide))

theorem case5SourceBlock0RowsPart16Item2 : case5RowOk ((0,⟨1,0,1,4,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry66 case5BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart16Item2 : decide (((0,⟨1,0,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry66 case5BEntryMem66 (by decide))

theorem case5SourceBlock0RowsPart16Item3 : case5RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart16Item3 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock0RowsPart16 : case5RowsForBlock0Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part16, List.all_cons, List.all_nil, case5SourceBlock0RowsPart16Item0, case5SourceBlock0RowsPart16Item1, case5SourceBlock0RowsPart16Item2, case5SourceBlock0RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart16 :
    case5RowsForBlock0Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart16Item0 (case5BoolAndTrue case5SourceBlock0KeysPart16Item1 (case5BoolAndTrue case5SourceBlock0KeysPart16Item2 (case5BoolAndTrue case5SourceBlock0KeysPart16Item3 rfl))))

theorem case5SourceBlock0RowsPart17Item0 : case5RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart17Item0 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock0RowsPart17Item1 : case5RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart17Item1 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock0RowsPart17Item2 : case5RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart17Item2 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70 (by decide))

theorem case5SourceBlock0RowsPart17Item3 : case5RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart16Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart17Item3 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71 (by decide))

theorem case5SourceBlock0RowsPart17 : case5RowsForBlock0Part17.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part17, List.all_cons, List.all_nil, case5SourceBlock0RowsPart17Item0, case5SourceBlock0RowsPart17Item1, case5SourceBlock0RowsPart17Item2, case5SourceBlock0RowsPart17Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart17 :
    case5RowsForBlock0Part17.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart17Item0 (case5BoolAndTrue case5SourceBlock0KeysPart17Item1 (case5BoolAndTrue case5SourceBlock0KeysPart17Item2 (case5BoolAndTrue case5SourceBlock0KeysPart17Item3 rfl))))

private theorem case5SourceBlock0RowsPart18Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry72.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry73.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry74.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry75.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry76.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry77.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry78.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry79.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart18Item0 : case5RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry72 case5BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart18Item0 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry72 case5BEntryMem72 (by decide))

theorem case5SourceBlock0RowsPart18Item1 : case5RowOk ((0,⟨1,0,2,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry73 case5BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart18Item1 : decide (((0,⟨1,0,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry73 case5BEntryMem73 (by decide))

theorem case5SourceBlock0RowsPart18Item2 : case5RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart18Item2 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock0RowsPart18Item3 : case5RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart18Item3 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75 (by decide))

theorem case5SourceBlock0RowsPart18 : case5RowsForBlock0Part18.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part18, List.all_cons, List.all_nil, case5SourceBlock0RowsPart18Item0, case5SourceBlock0RowsPart18Item1, case5SourceBlock0RowsPart18Item2, case5SourceBlock0RowsPart18Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart18 :
    case5RowsForBlock0Part18.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart18Item0 (case5BoolAndTrue case5SourceBlock0KeysPart18Item1 (case5BoolAndTrue case5SourceBlock0KeysPart18Item2 (case5BoolAndTrue case5SourceBlock0KeysPart18Item3 rfl))))

theorem case5SourceBlock0RowsPart19Item0 : case5RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart19Item0 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76 (by decide))

theorem case5SourceBlock0RowsPart19Item1 : case5RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry77 case5BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart19Item1 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry77 case5BEntryMem77 (by decide))

theorem case5SourceBlock0RowsPart19Item2 : case5RowOk ((0,⟨1,0,2,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry78 case5BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart19Item2 : decide (((0,⟨1,0,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry78 case5BEntryMem78 (by decide))

theorem case5SourceBlock0RowsPart19Item3 : case5RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart18Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart19Item3 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79 (by decide))

theorem case5SourceBlock0RowsPart19 : case5RowsForBlock0Part19.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part19, List.all_cons, List.all_nil, case5SourceBlock0RowsPart19Item0, case5SourceBlock0RowsPart19Item1, case5SourceBlock0RowsPart19Item2, case5SourceBlock0RowsPart19Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart19 :
    case5RowsForBlock0Part19.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart19Item0 (case5BoolAndTrue case5SourceBlock0KeysPart19Item1 (case5BoolAndTrue case5SourceBlock0KeysPart19Item2 (case5BoolAndTrue case5SourceBlock0KeysPart19Item3 rfl))))

private theorem case5SourceBlock0RowsPart20Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry80.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry81.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry82.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry83.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry84.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry85.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry86.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry87.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart20Item0 : case5RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry80 case5BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart20Item0 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry80 case5BEntryMem80 (by decide))

theorem case5SourceBlock0RowsPart20Item1 : case5RowOk ((0,⟨1,0,2,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry81 case5BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart20Item1 : decide (((0,⟨1,0,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry81 case5BEntryMem81 (by decide))

theorem case5SourceBlock0RowsPart20Item2 : case5RowOk ((0,⟨1,0,2,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry82 case5BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart20Item2 : decide (((0,⟨1,0,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry82 case5BEntryMem82 (by decide))

theorem case5SourceBlock0RowsPart20Item3 : case5RowOk ((0,⟨1,0,2,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry83 case5BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart20Item3 : decide (((0,⟨1,0,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry83 case5BEntryMem83 (by decide))

theorem case5SourceBlock0RowsPart20 : case5RowsForBlock0Part20.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part20, List.all_cons, List.all_nil, case5SourceBlock0RowsPart20Item0, case5SourceBlock0RowsPart20Item1, case5SourceBlock0RowsPart20Item2, case5SourceBlock0RowsPart20Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart20 :
    case5RowsForBlock0Part20.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart20Item0 (case5BoolAndTrue case5SourceBlock0KeysPart20Item1 (case5BoolAndTrue case5SourceBlock0KeysPart20Item2 (case5BoolAndTrue case5SourceBlock0KeysPart20Item3 rfl))))

theorem case5SourceBlock0RowsPart21Item0 : case5RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry84 case5BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart21Item0 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry84 case5BEntryMem84 (by decide))

theorem case5SourceBlock0RowsPart21Item1 : case5RowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry85 case5BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart21Item1 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry85 case5BEntryMem85 (by decide))

theorem case5SourceBlock0RowsPart21Item2 : case5RowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry86 case5BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart21Item2 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry86 case5BEntryMem86 (by decide))

theorem case5SourceBlock0RowsPart21Item3 : case5RowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry87 case5BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart20Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart21Item3 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry87 case5BEntryMem87 (by decide))

theorem case5SourceBlock0RowsPart21 : case5RowsForBlock0Part21.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part21, List.all_cons, List.all_nil, case5SourceBlock0RowsPart21Item0, case5SourceBlock0RowsPart21Item1, case5SourceBlock0RowsPart21Item2, case5SourceBlock0RowsPart21Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart21 :
    case5RowsForBlock0Part21.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart21Item0 (case5BoolAndTrue case5SourceBlock0KeysPart21Item1 (case5BoolAndTrue case5SourceBlock0KeysPart21Item2 (case5BoolAndTrue case5SourceBlock0KeysPart21Item3 rfl))))

private theorem case5SourceBlock0RowsPart22Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock0RowsPart22Item0 : case5RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).1).1).1)
theorem case5SourceBlock0KeysPart22Item0 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock0RowsPart22Item1 : case5RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).1).1).2)
theorem case5SourceBlock0KeysPart22Item1 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock0RowsPart22Item2 : case5RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).1).2).1)
theorem case5SourceBlock0KeysPart22Item2 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock0RowsPart22Item3 : case5RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).1).2).2)
theorem case5SourceBlock0KeysPart22Item3 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock0RowsPart22 : case5RowsForBlock0Part22.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part22, List.all_cons, List.all_nil, case5SourceBlock0RowsPart22Item0, case5SourceBlock0RowsPart22Item1, case5SourceBlock0RowsPart22Item2, case5SourceBlock0RowsPart22Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart22 :
    case5RowsForBlock0Part22.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart22Item0 (case5BoolAndTrue case5SourceBlock0KeysPart22Item1 (case5BoolAndTrue case5SourceBlock0KeysPart22Item2 (case5BoolAndTrue case5SourceBlock0KeysPart22Item3 rfl))))

theorem case5SourceBlock0RowsPart23Item0 : case5RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).2).1).1)
theorem case5SourceBlock0KeysPart23Item0 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock0RowsPart23Item1 : case5RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).2).1).2)
theorem case5SourceBlock0KeysPart23Item1 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock0RowsPart23Item2 : case5RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).2).2).1)
theorem case5SourceBlock0KeysPart23Item2 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock0RowsPart23Item3 : case5RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock0RowsPart22Item0_batch).2).2).2)
theorem case5SourceBlock0KeysPart23Item3 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock0RowsPart23 : case5RowsForBlock0Part23.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part23, List.all_cons, List.all_nil, case5SourceBlock0RowsPart23Item0, case5SourceBlock0RowsPart23Item1, case5SourceBlock0RowsPart23Item2, case5SourceBlock0RowsPart23Item3, Bool.true_and]

theorem case5SourceBlock0KeysPart23 :
    case5RowsForBlock0Part23.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart23Item0 (case5BoolAndTrue case5SourceBlock0KeysPart23Item1 (case5BoolAndTrue case5SourceBlock0KeysPart23Item2 (case5BoolAndTrue case5SourceBlock0KeysPart23Item3 rfl))))

private theorem case5SourceBlock0RowsPart24Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 0) case5BEntry97.2)) = true := by decide +kernel

theorem case5SourceBlock0RowsPart24Item0 : case5RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock0RowsPart24Item0_batch).1)
theorem case5SourceBlock0KeysPart24Item0 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock0RowsPart24Item1 : case5RowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock0RowsPart24Item0_batch).2)
theorem case5SourceBlock0KeysPart24Item1 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock0RowsPart24 : case5RowsForBlock0Part24.all case5RowOk = true := by
  simp only [case5RowsForBlock0Part24, List.all_cons, List.all_nil, case5SourceBlock0RowsPart24Item0, case5SourceBlock0RowsPart24Item1, Bool.true_and]

theorem case5SourceBlock0KeysPart24 :
    case5RowsForBlock0Part24.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock0KeysPart24Item0 (case5BoolAndTrue case5SourceBlock0KeysPart24Item1 rfl))

theorem case5SourceBlock0Rows :
    case5RangeCheck case5ActualBlockRowsOK 0 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock0.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart24 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart24 p hPart24
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock0RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock0RowsPart0 p hp

theorem case5SourceBlock0Keys :
    case5RangeCheck case5ActualBlockKeysOK 0 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart24 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart24 p hPart24
  rcases or_comm.mp (List.mem_append.mp hp) with hPart23 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart23 p hPart23
  rcases or_comm.mp (List.mem_append.mp hp) with hPart22 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart22 p hPart22
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock0KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock0KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
