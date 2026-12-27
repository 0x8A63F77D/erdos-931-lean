module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock0Enum :
    case7RangeCheck case7RowBlockCheck 0 1 = true :=
  case7BoundedRows_check 0 (by decide +kernel)

private theorem case7SourceBlock0RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry7.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart0Item0 : case7RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart0Item0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock0RowsPart0Item1 : case7RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart0Item1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock0RowsPart0Item2 : case7RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart0Item2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock0RowsPart0Item3 : case7RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart0Item3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock0RowsPart0 : case7RowsForBlock0Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part0, List.all_cons, List.all_nil, case7SourceBlock0RowsPart0Item0, case7SourceBlock0RowsPart0Item1, case7SourceBlock0RowsPart0Item2, case7SourceBlock0RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart0 :
    case7RowsForBlock0Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart0Item0 (case7BoolAndTrue case7SourceBlock0KeysPart0Item1 (case7BoolAndTrue case7SourceBlock0KeysPart0Item2 (case7BoolAndTrue case7SourceBlock0KeysPart0Item3 rfl))))

theorem case7SourceBlock0RowsPart1Item0 : case7RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart1Item0 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock0RowsPart1Item1 : case7RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart1Item1 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock0RowsPart1Item2 : case7RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart1Item2 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock0RowsPart1Item3 : case7RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart1Item3 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock0RowsPart1 : case7RowsForBlock0Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part1, List.all_cons, List.all_nil, case7SourceBlock0RowsPart1Item0, case7SourceBlock0RowsPart1Item1, case7SourceBlock0RowsPart1Item2, case7SourceBlock0RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart1 :
    case7RowsForBlock0Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart1Item0 (case7BoolAndTrue case7SourceBlock0KeysPart1Item1 (case7BoolAndTrue case7SourceBlock0KeysPart1Item2 (case7BoolAndTrue case7SourceBlock0KeysPart1Item3 rfl))))

private theorem case7SourceBlock0RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry8.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry9.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry10.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry11.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry13.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry14.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry15.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart2Item0 : case7RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart2Item0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8 (by decide))

theorem case7SourceBlock0RowsPart2Item1 : case7RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry9 case7BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart2Item1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry9 case7BEntryMem9 (by decide))

theorem case7SourceBlock0RowsPart2Item2 : case7RowOk ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry10 case7BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart2Item2 : decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case7RowKey) case7BEntry10 case7BEntryMem10 (by decide))

theorem case7SourceBlock0RowsPart2Item3 : case7RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart2Item3 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock0RowsPart2 : case7RowsForBlock0Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part2, List.all_cons, List.all_nil, case7SourceBlock0RowsPart2Item0, case7SourceBlock0RowsPart2Item1, case7SourceBlock0RowsPart2Item2, case7SourceBlock0RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart2 :
    case7RowsForBlock0Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart2Item0 (case7BoolAndTrue case7SourceBlock0KeysPart2Item1 (case7BoolAndTrue case7SourceBlock0KeysPart2Item2 (case7BoolAndTrue case7SourceBlock0KeysPart2Item3 rfl))))

theorem case7SourceBlock0RowsPart3Item0 : case7RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart3Item0 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock0RowsPart3Item1 : case7RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart3Item1 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock0RowsPart3Item2 : case7RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart3Item2 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock0RowsPart3Item3 : case7RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart3Item3 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock0RowsPart3 : case7RowsForBlock0Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part3, List.all_cons, List.all_nil, case7SourceBlock0RowsPart3Item0, case7SourceBlock0RowsPart3Item1, case7SourceBlock0RowsPart3Item2, case7SourceBlock0RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart3 :
    case7RowsForBlock0Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart3Item0 (case7BoolAndTrue case7SourceBlock0KeysPart3Item1 (case7BoolAndTrue case7SourceBlock0KeysPart3Item2 (case7BoolAndTrue case7SourceBlock0KeysPart3Item3 rfl))))

private theorem case7SourceBlock0RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry16.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry17.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry18.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry19.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry21.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry23.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart4Item0 : case7RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart4Item0 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock0RowsPart4Item1 : case7RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart4Item1 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17 (by decide))

theorem case7SourceBlock0RowsPart4Item2 : case7RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry18 case7BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart4Item2 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry18 case7BEntryMem18 (by decide))

theorem case7SourceBlock0RowsPart4Item3 : case7RowOk ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry19 case7BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart4Item3 : decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case7RowKey) case7BEntry19 case7BEntryMem19 (by decide))

theorem case7SourceBlock0RowsPart4 : case7RowsForBlock0Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part4, List.all_cons, List.all_nil, case7SourceBlock0RowsPart4Item0, case7SourceBlock0RowsPart4Item1, case7SourceBlock0RowsPart4Item2, case7SourceBlock0RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart4 :
    case7RowsForBlock0Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart4Item0 (case7BoolAndTrue case7SourceBlock0KeysPart4Item1 (case7BoolAndTrue case7SourceBlock0KeysPart4Item2 (case7BoolAndTrue case7SourceBlock0KeysPart4Item3 rfl))))

theorem case7SourceBlock0RowsPart5Item0 : case7RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart5Item0 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock0RowsPart5Item1 : case7RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart5Item1 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock0RowsPart5Item2 : case7RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart5Item2 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock0RowsPart5Item3 : case7RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart5Item3 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock0RowsPart5 : case7RowsForBlock0Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part5, List.all_cons, List.all_nil, case7SourceBlock0RowsPart5Item0, case7SourceBlock0RowsPart5Item1, case7SourceBlock0RowsPart5Item2, case7SourceBlock0RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart5 :
    case7RowsForBlock0Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart5Item0 (case7BoolAndTrue case7SourceBlock0KeysPart5Item1 (case7BoolAndTrue case7SourceBlock0KeysPart5Item2 (case7BoolAndTrue case7SourceBlock0KeysPart5Item3 rfl))))

private theorem case7SourceBlock0RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry24.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry25.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry26.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry27.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry28.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry29.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry30.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry31.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart6Item0 : case7RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart6Item0 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24 (by decide))

theorem case7SourceBlock0RowsPart6Item1 : case7RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry25 case7BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart6Item1 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry25 case7BEntryMem25 (by decide))

theorem case7SourceBlock0RowsPart6Item2 : case7RowOk ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry26 case7BEntryMem26
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart6Item2 : decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case7RowKey) case7BEntry26 case7BEntryMem26 (by decide))

theorem case7SourceBlock0RowsPart6Item3 : case7RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart6Item3 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock0RowsPart6 : case7RowsForBlock0Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part6, List.all_cons, List.all_nil, case7SourceBlock0RowsPart6Item0, case7SourceBlock0RowsPart6Item1, case7SourceBlock0RowsPart6Item2, case7SourceBlock0RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart6 :
    case7RowsForBlock0Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart6Item0 (case7BoolAndTrue case7SourceBlock0KeysPart6Item1 (case7BoolAndTrue case7SourceBlock0KeysPart6Item2 (case7BoolAndTrue case7SourceBlock0KeysPart6Item3 rfl))))

theorem case7SourceBlock0RowsPart7Item0 : case7RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart7Item0 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock0RowsPart7Item1 : case7RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart7Item1 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29 (by decide))

theorem case7SourceBlock0RowsPart7Item2 : case7RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry30 case7BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart7Item2 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry30 case7BEntryMem30 (by decide))

theorem case7SourceBlock0RowsPart7Item3 : case7RowOk ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry31 case7BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart7Item3 : decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case7RowKey) case7BEntry31 case7BEntryMem31 (by decide))

theorem case7SourceBlock0RowsPart7 : case7RowsForBlock0Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part7, List.all_cons, List.all_nil, case7SourceBlock0RowsPart7Item0, case7SourceBlock0RowsPart7Item1, case7SourceBlock0RowsPart7Item2, case7SourceBlock0RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart7 :
    case7RowsForBlock0Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart7Item0 (case7BoolAndTrue case7SourceBlock0KeysPart7Item1 (case7BoolAndTrue case7SourceBlock0KeysPart7Item2 (case7BoolAndTrue case7SourceBlock0KeysPart7Item3 rfl))))

private theorem case7SourceBlock0RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry32.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry33.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry34.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry35.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry37.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry38.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry39.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart8Item0 : case7RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart8Item0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32 (by decide))

theorem case7SourceBlock0RowsPart8Item1 : case7RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry33 case7BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart8Item1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry33 case7BEntryMem33 (by decide))

theorem case7SourceBlock0RowsPart8Item2 : case7RowOk ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry34 case7BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart8Item2 : decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case7RowKey) case7BEntry34 case7BEntryMem34 (by decide))

theorem case7SourceBlock0RowsPart8Item3 : case7RowOk ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry35 case7BEntryMem35
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart8Item3 : decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case7RowKey) case7BEntry35 case7BEntryMem35 (by decide))

theorem case7SourceBlock0RowsPart8 : case7RowsForBlock0Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part8, List.all_cons, List.all_nil, case7SourceBlock0RowsPart8Item0, case7SourceBlock0RowsPart8Item1, case7SourceBlock0RowsPart8Item2, case7SourceBlock0RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart8 :
    case7RowsForBlock0Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart8Item0 (case7BoolAndTrue case7SourceBlock0KeysPart8Item1 (case7BoolAndTrue case7SourceBlock0KeysPart8Item2 (case7BoolAndTrue case7SourceBlock0KeysPart8Item3 rfl))))

theorem case7SourceBlock0RowsPart9Item0 : case7RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart9Item0 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock0RowsPart9Item1 : case7RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart9Item1 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock0RowsPart9Item2 : case7RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart9Item2 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock0RowsPart9Item3 : case7RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart9Item3 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39 (by decide))

theorem case7SourceBlock0RowsPart9 : case7RowsForBlock0Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part9, List.all_cons, List.all_nil, case7SourceBlock0RowsPart9Item0, case7SourceBlock0RowsPart9Item1, case7SourceBlock0RowsPart9Item2, case7SourceBlock0RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart9 :
    case7RowsForBlock0Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart9Item0 (case7BoolAndTrue case7SourceBlock0KeysPart9Item1 (case7BoolAndTrue case7SourceBlock0KeysPart9Item2 (case7BoolAndTrue case7SourceBlock0KeysPart9Item3 rfl))))

private theorem case7SourceBlock0RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry40.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry41.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry42.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry43.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry44.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry45.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry46.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry47.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart10Item0 : case7RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart10Item0 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40 (by decide))

theorem case7SourceBlock0RowsPart10Item1 : case7RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry41 case7BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart10Item1 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry41 case7BEntryMem41 (by decide))

theorem case7SourceBlock0RowsPart10Item2 : case7RowOk ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry42 case7BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart10Item2 : decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,6,0⟩) : ℕ × Case7RowKey) case7BEntry42 case7BEntryMem42 (by decide))

theorem case7SourceBlock0RowsPart10Item3 : case7RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart10Item3 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock0RowsPart10 : case7RowsForBlock0Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part10, List.all_cons, List.all_nil, case7SourceBlock0RowsPart10Item0, case7SourceBlock0RowsPart10Item1, case7SourceBlock0RowsPart10Item2, case7SourceBlock0RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart10 :
    case7RowsForBlock0Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart10Item0 (case7BoolAndTrue case7SourceBlock0KeysPart10Item1 (case7BoolAndTrue case7SourceBlock0KeysPart10Item2 (case7BoolAndTrue case7SourceBlock0KeysPart10Item3 rfl))))

theorem case7SourceBlock0RowsPart11Item0 : case7RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart11Item0 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44 (by decide))

theorem case7SourceBlock0RowsPart11Item1 : case7RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart11Item1 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45 (by decide))

theorem case7SourceBlock0RowsPart11Item2 : case7RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry46 case7BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart11Item2 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry46 case7BEntryMem46 (by decide))

theorem case7SourceBlock0RowsPart11Item3 : case7RowOk ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry47 case7BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart11Item3 : decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,4,1⟩) : ℕ × Case7RowKey) case7BEntry47 case7BEntryMem47 (by decide))

theorem case7SourceBlock0RowsPart11 : case7RowsForBlock0Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part11, List.all_cons, List.all_nil, case7SourceBlock0RowsPart11Item0, case7SourceBlock0RowsPart11Item1, case7SourceBlock0RowsPart11Item2, case7SourceBlock0RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart11 :
    case7RowsForBlock0Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart11Item0 (case7BoolAndTrue case7SourceBlock0KeysPart11Item1 (case7BoolAndTrue case7SourceBlock0KeysPart11Item2 (case7BoolAndTrue case7SourceBlock0KeysPart11Item3 rfl))))

private theorem case7SourceBlock0RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry48.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry49.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry50.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry51.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry52.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry53.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry54.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry55.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart12Item0 : case7RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart12Item0 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48 (by decide))

theorem case7SourceBlock0RowsPart12Item1 : case7RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry49 case7BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart12Item1 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry49 case7BEntryMem49 (by decide))

theorem case7SourceBlock0RowsPart12Item2 : case7RowOk ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry50 case7BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart12Item2 : decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,2,2⟩) : ℕ × Case7RowKey) case7BEntry50 case7BEntryMem50 (by decide))

theorem case7SourceBlock0RowsPart12Item3 : case7RowOk ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry51 case7BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart12Item3 : decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,2,0,3⟩) : ℕ × Case7RowKey) case7BEntry51 case7BEntryMem51 (by decide))

theorem case7SourceBlock0RowsPart12 : case7RowsForBlock0Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part12, List.all_cons, List.all_nil, case7SourceBlock0RowsPart12Item0, case7SourceBlock0RowsPart12Item1, case7SourceBlock0RowsPart12Item2, case7SourceBlock0RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart12 :
    case7RowsForBlock0Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart12Item0 (case7BoolAndTrue case7SourceBlock0KeysPart12Item1 (case7BoolAndTrue case7SourceBlock0KeysPart12Item2 (case7BoolAndTrue case7SourceBlock0KeysPart12Item3 rfl))))

theorem case7SourceBlock0RowsPart13Item0 : case7RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart13Item0 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52 (by decide))

theorem case7SourceBlock0RowsPart13Item1 : case7RowOk ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry53 case7BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart13Item1 : decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry53 case7BEntryMem53 (by decide))

theorem case7SourceBlock0RowsPart13Item2 : case7RowOk ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry54 case7BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart13Item2 : decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,3,2,0⟩) : ℕ × Case7RowKey) case7BEntry54 case7BEntryMem54 (by decide))

theorem case7SourceBlock0RowsPart13Item3 : case7RowOk ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry55 case7BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart13Item3 : decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,1,3,0,1⟩) : ℕ × Case7RowKey) case7BEntry55 case7BEntryMem55 (by decide))

theorem case7SourceBlock0RowsPart13 : case7RowsForBlock0Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part13, List.all_cons, List.all_nil, case7SourceBlock0RowsPart13Item0, case7SourceBlock0RowsPart13Item1, case7SourceBlock0RowsPart13Item2, case7SourceBlock0RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart13 :
    case7RowsForBlock0Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,1,3,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart13Item0 (case7BoolAndTrue case7SourceBlock0KeysPart13Item1 (case7BoolAndTrue case7SourceBlock0KeysPart13Item2 (case7BoolAndTrue case7SourceBlock0KeysPart13Item3 rfl))))

private theorem case7SourceBlock0RowsPart14Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry56.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry57.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry58.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry59.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry60.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry61.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry62.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry63.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart14Item0 : case7RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart14Item0 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock0RowsPart14Item1 : case7RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart14Item1 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57 (by decide))

theorem case7SourceBlock0RowsPart14Item2 : case7RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart14Item2 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58 (by decide))

theorem case7SourceBlock0RowsPart14Item3 : case7RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry59 case7BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart14Item3 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry59 case7BEntryMem59 (by decide))

theorem case7SourceBlock0RowsPart14 : case7RowsForBlock0Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part14, List.all_cons, List.all_nil, case7SourceBlock0RowsPart14Item0, case7SourceBlock0RowsPart14Item1, case7SourceBlock0RowsPart14Item2, case7SourceBlock0RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart14 :
    case7RowsForBlock0Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart14Item0 (case7BoolAndTrue case7SourceBlock0KeysPart14Item1 (case7BoolAndTrue case7SourceBlock0KeysPart14Item2 (case7BoolAndTrue case7SourceBlock0KeysPart14Item3 rfl))))

theorem case7SourceBlock0RowsPart15Item0 : case7RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry60 case7BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart15Item0 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry60 case7BEntryMem60 (by decide))

theorem case7SourceBlock0RowsPart15Item1 : case7RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart15Item1 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61 (by decide))

theorem case7SourceBlock0RowsPart15Item2 : case7RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry62 case7BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart15Item2 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry62 case7BEntryMem62 (by decide))

theorem case7SourceBlock0RowsPart15Item3 : case7RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry63 case7BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart14Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart15Item3 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry63 case7BEntryMem63 (by decide))

theorem case7SourceBlock0RowsPart15 : case7RowsForBlock0Part15.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part15, List.all_cons, List.all_nil, case7SourceBlock0RowsPart15Item0, case7SourceBlock0RowsPart15Item1, case7SourceBlock0RowsPart15Item2, case7SourceBlock0RowsPart15Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart15 :
    case7RowsForBlock0Part15.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart15Item0 (case7BoolAndTrue case7SourceBlock0KeysPart15Item1 (case7BoolAndTrue case7SourceBlock0KeysPart15Item2 (case7BoolAndTrue case7SourceBlock0KeysPart15Item3 rfl))))

private theorem case7SourceBlock0RowsPart16Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry64.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry71.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart16Item0 : case7RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry64 case7BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart16Item0 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry64 case7BEntryMem64 (by decide))

theorem case7SourceBlock0RowsPart16Item1 : case7RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart16Item1 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock0RowsPart16Item2 : case7RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart16Item2 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock0RowsPart16Item3 : case7RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart16Item3 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock0RowsPart16 : case7RowsForBlock0Part16.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part16, List.all_cons, List.all_nil, case7SourceBlock0RowsPart16Item0, case7SourceBlock0RowsPart16Item1, case7SourceBlock0RowsPart16Item2, case7SourceBlock0RowsPart16Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart16 :
    case7RowsForBlock0Part16.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart16Item0 (case7BoolAndTrue case7SourceBlock0KeysPart16Item1 (case7BoolAndTrue case7SourceBlock0KeysPart16Item2 (case7BoolAndTrue case7SourceBlock0KeysPart16Item3 rfl))))

theorem case7SourceBlock0RowsPart17Item0 : case7RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart17Item0 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock0RowsPart17Item1 : case7RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart17Item1 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock0RowsPart17Item2 : case7RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart17Item2 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock0RowsPart17Item3 : case7RowOk ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart16Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart17Item3 : decide (((0,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock0RowsPart17 : case7RowsForBlock0Part17.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part17, List.all_cons, List.all_nil, case7SourceBlock0RowsPart17Item0, case7SourceBlock0RowsPart17Item1, case7SourceBlock0RowsPart17Item2, case7SourceBlock0RowsPart17Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart17 :
    case7RowsForBlock0Part17.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart17Item0 (case7BoolAndTrue case7SourceBlock0KeysPart17Item1 (case7BoolAndTrue case7SourceBlock0KeysPart17Item2 (case7BoolAndTrue case7SourceBlock0KeysPart17Item3 rfl))))

private theorem case7SourceBlock0RowsPart18Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry75.2))) && (((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry77.2)) && ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry78.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry79.2)))) = true := by decide +kernel

theorem case7SourceBlock0RowsPart18Item0 : case7RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).1).1).1)
theorem case7SourceBlock0KeysPart18Item0 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock0RowsPart18Item1 : case7RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).1).1).2)
theorem case7SourceBlock0KeysPart18Item1 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock0RowsPart18Item2 : case7RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).1).2).1)
theorem case7SourceBlock0KeysPart18Item2 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock0RowsPart18Item3 : case7RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).1).2).2)
theorem case7SourceBlock0KeysPart18Item3 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock0RowsPart18 : case7RowsForBlock0Part18.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part18, List.all_cons, List.all_nil, case7SourceBlock0RowsPart18Item0, case7SourceBlock0RowsPart18Item1, case7SourceBlock0RowsPart18Item2, case7SourceBlock0RowsPart18Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart18 :
    case7RowsForBlock0Part18.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart18Item0 (case7BoolAndTrue case7SourceBlock0KeysPart18Item1 (case7BoolAndTrue case7SourceBlock0KeysPart18Item2 (case7BoolAndTrue case7SourceBlock0KeysPart18Item3 rfl))))

theorem case7SourceBlock0RowsPart19Item0 : case7RowOk ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).2).1).1)
theorem case7SourceBlock0KeysPart19Item0 : decide (((0,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock0RowsPart19Item1 : case7RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).2).1).2)
theorem case7SourceBlock0KeysPart19Item1 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock0RowsPart19Item2 : case7RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).2).2).1)
theorem case7SourceBlock0KeysPart19Item2 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock0RowsPart19Item3 : case7RowOk ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock0RowsPart18Item0_batch).2).2).2)
theorem case7SourceBlock0KeysPart19Item3 : decide (((0,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock0RowsPart19 : case7RowsForBlock0Part19.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part19, List.all_cons, List.all_nil, case7SourceBlock0RowsPart19Item0, case7SourceBlock0RowsPart19Item1, case7SourceBlock0RowsPart19Item2, case7SourceBlock0RowsPart19Item3, Bool.true_and]

theorem case7SourceBlock0KeysPart19 :
    case7RowsForBlock0Part19.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart19Item0 (case7BoolAndTrue case7SourceBlock0KeysPart19Item1 (case7BoolAndTrue case7SourceBlock0KeysPart19Item2 (case7BoolAndTrue case7SourceBlock0KeysPart19Item3 rfl))))

private theorem case7SourceBlock0RowsPart20Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 0) case7BEntry81.2)) = true := by decide +kernel

theorem case7SourceBlock0RowsPart20Item0 : case7RowOk ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock0RowsPart20Item0_batch).1)
theorem case7SourceBlock0KeysPart20Item0 : decide (((0,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock0RowsPart20Item1 : case7RowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock0RowsPart20Item0_batch).2)
theorem case7SourceBlock0KeysPart20Item1 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry81 case7BEntryMem81 (by decide))

theorem case7SourceBlock0RowsPart20 : case7RowsForBlock0Part20.all case7RowOk = true := by
  simp only [case7RowsForBlock0Part20, List.all_cons, List.all_nil, case7SourceBlock0RowsPart20Item0, case7SourceBlock0RowsPart20Item1, Bool.true_and]

theorem case7SourceBlock0KeysPart20 :
    case7RowsForBlock0Part20.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock0KeysPart20Item0 (case7BoolAndTrue case7SourceBlock0KeysPart20Item1 rfl))

theorem case7SourceBlock0Rows :
    case7RangeCheck case7ActualBlockRowsOK 0 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock0.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock0RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock0RowsPart0 p hp

theorem case7SourceBlock0Keys :
    case7RangeCheck case7ActualBlockKeysOK 0 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock0KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock0KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
