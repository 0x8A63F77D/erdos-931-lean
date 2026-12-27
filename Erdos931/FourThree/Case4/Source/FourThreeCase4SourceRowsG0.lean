module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock0Enum :
    case4RangeCheck case4RowBlockCheck 0 1 = true :=
  case4BoundedRows_check 0 (by decide +kernel)

private theorem case4SourceBlock0RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart0Item0 : case4RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart0Item0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock0RowsPart0Item1 : case4RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart0Item1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock0RowsPart0Item2 : case4RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart0Item2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock0RowsPart0Item3 : case4RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart0Item3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock0RowsPart0 : case4RowsForBlock0Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part0, List.all_cons, List.all_nil, case4SourceBlock0RowsPart0Item0, case4SourceBlock0RowsPart0Item1, case4SourceBlock0RowsPart0Item2, case4SourceBlock0RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart0 :
    case4RowsForBlock0Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart0Item0 (case4BoolAndTrue case4SourceBlock0KeysPart0Item1 (case4BoolAndTrue case4SourceBlock0KeysPart0Item2 (case4BoolAndTrue case4SourceBlock0KeysPart0Item3 rfl))))

theorem case4SourceBlock0RowsPart1Item0 : case4RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart1Item0 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock0RowsPart1Item1 : case4RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart1Item1 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock0RowsPart1Item2 : case4RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart1Item2 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock0RowsPart1Item3 : case4RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart1Item3 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock0RowsPart1 : case4RowsForBlock0Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part1, List.all_cons, List.all_nil, case4SourceBlock0RowsPart1Item0, case4SourceBlock0RowsPart1Item1, case4SourceBlock0RowsPart1Item2, case4SourceBlock0RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart1 :
    case4RowsForBlock0Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart1Item0 (case4BoolAndTrue case4SourceBlock0KeysPart1Item1 (case4BoolAndTrue case4SourceBlock0KeysPart1Item2 (case4BoolAndTrue case4SourceBlock0KeysPart1Item3 rfl))))

private theorem case4SourceBlock0RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry8.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry9.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry10.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry11.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry13.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry15.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart2Item0 : case4RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart2Item0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8 (by decide))

theorem case4SourceBlock0RowsPart2Item1 : case4RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry9 case4BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart2Item1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry9 case4BEntryMem9 (by decide))

theorem case4SourceBlock0RowsPart2Item2 : case4RowOk ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry10 case4BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart2Item2 : decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case4RowKey) case4BEntry10 case4BEntryMem10 (by decide))

theorem case4SourceBlock0RowsPart2Item3 : case4RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart2Item3 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock0RowsPart2 : case4RowsForBlock0Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part2, List.all_cons, List.all_nil, case4SourceBlock0RowsPart2Item0, case4SourceBlock0RowsPart2Item1, case4SourceBlock0RowsPart2Item2, case4SourceBlock0RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart2 :
    case4RowsForBlock0Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart2Item0 (case4BoolAndTrue case4SourceBlock0KeysPart2Item1 (case4BoolAndTrue case4SourceBlock0KeysPart2Item2 (case4BoolAndTrue case4SourceBlock0KeysPart2Item3 rfl))))

theorem case4SourceBlock0RowsPart3Item0 : case4RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart3Item0 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock0RowsPart3Item1 : case4RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart3Item1 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock0RowsPart3Item2 : case4RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart3Item2 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock0RowsPart3Item3 : case4RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart3Item3 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock0RowsPart3 : case4RowsForBlock0Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part3, List.all_cons, List.all_nil, case4SourceBlock0RowsPart3Item0, case4SourceBlock0RowsPart3Item1, case4SourceBlock0RowsPart3Item2, case4SourceBlock0RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart3 :
    case4RowsForBlock0Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart3Item0 (case4BoolAndTrue case4SourceBlock0KeysPart3Item1 (case4BoolAndTrue case4SourceBlock0KeysPart3Item2 (case4BoolAndTrue case4SourceBlock0KeysPart3Item3 rfl))))

private theorem case4SourceBlock0RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry16.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry17.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry18.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry19.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry23.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart4Item0 : case4RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart4Item0 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock0RowsPart4Item1 : case4RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart4Item1 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17 (by decide))

theorem case4SourceBlock0RowsPart4Item2 : case4RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry18 case4BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart4Item2 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry18 case4BEntryMem18 (by decide))

theorem case4SourceBlock0RowsPart4Item3 : case4RowOk ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry19 case4BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart4Item3 : decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case4RowKey) case4BEntry19 case4BEntryMem19 (by decide))

theorem case4SourceBlock0RowsPart4 : case4RowsForBlock0Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part4, List.all_cons, List.all_nil, case4SourceBlock0RowsPart4Item0, case4SourceBlock0RowsPart4Item1, case4SourceBlock0RowsPart4Item2, case4SourceBlock0RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart4 :
    case4RowsForBlock0Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart4Item0 (case4BoolAndTrue case4SourceBlock0KeysPart4Item1 (case4BoolAndTrue case4SourceBlock0KeysPart4Item2 (case4BoolAndTrue case4SourceBlock0KeysPart4Item3 rfl))))

theorem case4SourceBlock0RowsPart5Item0 : case4RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart5Item0 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock0RowsPart5Item1 : case4RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart5Item1 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock0RowsPart5Item2 : case4RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart5Item2 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock0RowsPart5Item3 : case4RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart5Item3 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock0RowsPart5 : case4RowsForBlock0Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part5, List.all_cons, List.all_nil, case4SourceBlock0RowsPart5Item0, case4SourceBlock0RowsPart5Item1, case4SourceBlock0RowsPart5Item2, case4SourceBlock0RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart5 :
    case4RowsForBlock0Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart5Item0 (case4BoolAndTrue case4SourceBlock0KeysPart5Item1 (case4BoolAndTrue case4SourceBlock0KeysPart5Item2 (case4BoolAndTrue case4SourceBlock0KeysPart5Item3 rfl))))

private theorem case4SourceBlock0RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry24.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry25.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry26.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry27.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry28.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry29.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry30.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry31.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart6Item0 : case4RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart6Item0 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24 (by decide))

theorem case4SourceBlock0RowsPart6Item1 : case4RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry25 case4BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart6Item1 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry25 case4BEntryMem25 (by decide))

theorem case4SourceBlock0RowsPart6Item2 : case4RowOk ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry26 case4BEntryMem26
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart6Item2 : decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case4RowKey) case4BEntry26 case4BEntryMem26 (by decide))

theorem case4SourceBlock0RowsPart6Item3 : case4RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart6Item3 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock0RowsPart6 : case4RowsForBlock0Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part6, List.all_cons, List.all_nil, case4SourceBlock0RowsPart6Item0, case4SourceBlock0RowsPart6Item1, case4SourceBlock0RowsPart6Item2, case4SourceBlock0RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart6 :
    case4RowsForBlock0Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart6Item0 (case4BoolAndTrue case4SourceBlock0KeysPart6Item1 (case4BoolAndTrue case4SourceBlock0KeysPart6Item2 (case4BoolAndTrue case4SourceBlock0KeysPart6Item3 rfl))))

theorem case4SourceBlock0RowsPart7Item0 : case4RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart7Item0 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock0RowsPart7Item1 : case4RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart7Item1 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29 (by decide))

theorem case4SourceBlock0RowsPart7Item2 : case4RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry30 case4BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart7Item2 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry30 case4BEntryMem30 (by decide))

theorem case4SourceBlock0RowsPart7Item3 : case4RowOk ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry31 case4BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart7Item3 : decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case4RowKey) case4BEntry31 case4BEntryMem31 (by decide))

theorem case4SourceBlock0RowsPart7 : case4RowsForBlock0Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part7, List.all_cons, List.all_nil, case4SourceBlock0RowsPart7Item0, case4SourceBlock0RowsPart7Item1, case4SourceBlock0RowsPart7Item2, case4SourceBlock0RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart7 :
    case4RowsForBlock0Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart7Item0 (case4BoolAndTrue case4SourceBlock0KeysPart7Item1 (case4BoolAndTrue case4SourceBlock0KeysPart7Item2 (case4BoolAndTrue case4SourceBlock0KeysPart7Item3 rfl))))

private theorem case4SourceBlock0RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry32.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry33.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry34.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry35.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry36.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry37.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry38.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry39.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart8Item0 : case4RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart8Item0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32 (by decide))

theorem case4SourceBlock0RowsPart8Item1 : case4RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry33 case4BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart8Item1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry33 case4BEntryMem33 (by decide))

theorem case4SourceBlock0RowsPart8Item2 : case4RowOk ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry34 case4BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart8Item2 : decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case4RowKey) case4BEntry34 case4BEntryMem34 (by decide))

theorem case4SourceBlock0RowsPart8Item3 : case4RowOk ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry35 case4BEntryMem35
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart8Item3 : decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case4RowKey) case4BEntry35 case4BEntryMem35 (by decide))

theorem case4SourceBlock0RowsPart8 : case4RowsForBlock0Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part8, List.all_cons, List.all_nil, case4SourceBlock0RowsPart8Item0, case4SourceBlock0RowsPart8Item1, case4SourceBlock0RowsPart8Item2, case4SourceBlock0RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart8 :
    case4RowsForBlock0Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart8Item0 (case4BoolAndTrue case4SourceBlock0KeysPart8Item1 (case4BoolAndTrue case4SourceBlock0KeysPart8Item2 (case4BoolAndTrue case4SourceBlock0KeysPart8Item3 rfl))))

theorem case4SourceBlock0RowsPart9Item0 : case4RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart9Item0 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock0RowsPart9Item1 : case4RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart9Item1 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock0RowsPart9Item2 : case4RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart9Item2 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38 (by decide))

theorem case4SourceBlock0RowsPart9Item3 : case4RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart9Item3 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39 (by decide))

theorem case4SourceBlock0RowsPart9 : case4RowsForBlock0Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part9, List.all_cons, List.all_nil, case4SourceBlock0RowsPart9Item0, case4SourceBlock0RowsPart9Item1, case4SourceBlock0RowsPart9Item2, case4SourceBlock0RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart9 :
    case4RowsForBlock0Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart9Item0 (case4BoolAndTrue case4SourceBlock0KeysPart9Item1 (case4BoolAndTrue case4SourceBlock0KeysPart9Item2 (case4BoolAndTrue case4SourceBlock0KeysPart9Item3 rfl))))

private theorem case4SourceBlock0RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry40.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry41.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry42.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry43.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry44.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry45.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry46.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry47.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart10Item0 : case4RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry40 case4BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart10Item0 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry40 case4BEntryMem40 (by decide))

theorem case4SourceBlock0RowsPart10Item1 : case4RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry41 case4BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart10Item1 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case4RowKey) case4BEntry41 case4BEntryMem41 (by decide))

theorem case4SourceBlock0RowsPart10Item2 : case4RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart10Item2 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42 (by decide))

theorem case4SourceBlock0RowsPart10Item3 : case4RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart10Item3 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43 (by decide))

theorem case4SourceBlock0RowsPart10 : case4RowsForBlock0Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part10, List.all_cons, List.all_nil, case4SourceBlock0RowsPart10Item0, case4SourceBlock0RowsPart10Item1, case4SourceBlock0RowsPart10Item2, case4SourceBlock0RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart10 :
    case4RowsForBlock0Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart10Item0 (case4BoolAndTrue case4SourceBlock0KeysPart10Item1 (case4BoolAndTrue case4SourceBlock0KeysPart10Item2 (case4BoolAndTrue case4SourceBlock0KeysPart10Item3 rfl))))

theorem case4SourceBlock0RowsPart11Item0 : case4RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry44 case4BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart11Item0 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry44 case4BEntryMem44 (by decide))

theorem case4SourceBlock0RowsPart11Item1 : case4RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry45 case4BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart11Item1 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case4RowKey) case4BEntry45 case4BEntryMem45 (by decide))

theorem case4SourceBlock0RowsPart11Item2 : case4RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry46 case4BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart11Item2 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry46 case4BEntryMem46 (by decide))

theorem case4SourceBlock0RowsPart11Item3 : case4RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry47 case4BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart11Item3 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case4RowKey) case4BEntry47 case4BEntryMem47 (by decide))

theorem case4SourceBlock0RowsPart11 : case4RowsForBlock0Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part11, List.all_cons, List.all_nil, case4SourceBlock0RowsPart11Item0, case4SourceBlock0RowsPart11Item1, case4SourceBlock0RowsPart11Item2, case4SourceBlock0RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart11 :
    case4RowsForBlock0Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart11Item0 (case4BoolAndTrue case4SourceBlock0KeysPart11Item1 (case4BoolAndTrue case4SourceBlock0KeysPart11Item2 (case4BoolAndTrue case4SourceBlock0KeysPart11Item3 rfl))))

private theorem case4SourceBlock0RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry48.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry49.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry50.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry51.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry52.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry53.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry54.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry55.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart12Item0 : case4RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry48 case4BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart12Item0 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case4RowKey) case4BEntry48 case4BEntryMem48 (by decide))

theorem case4SourceBlock0RowsPart12Item1 : case4RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart12Item1 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock0RowsPart12Item2 : case4RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart12Item2 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock0RowsPart12Item3 : case4RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart12Item3 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51 (by decide))

theorem case4SourceBlock0RowsPart12 : case4RowsForBlock0Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part12, List.all_cons, List.all_nil, case4SourceBlock0RowsPart12Item0, case4SourceBlock0RowsPart12Item1, case4SourceBlock0RowsPart12Item2, case4SourceBlock0RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart12 :
    case4RowsForBlock0Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart12Item0 (case4BoolAndTrue case4SourceBlock0KeysPart12Item1 (case4BoolAndTrue case4SourceBlock0KeysPart12Item2 (case4BoolAndTrue case4SourceBlock0KeysPart12Item3 rfl))))

theorem case4SourceBlock0RowsPart13Item0 : case4RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart13Item0 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52 (by decide))

theorem case4SourceBlock0RowsPart13Item1 : case4RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry53 case4BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart13Item1 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry53 case4BEntryMem53 (by decide))

theorem case4SourceBlock0RowsPart13Item2 : case4RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry54 case4BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart13Item2 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry54 case4BEntryMem54 (by decide))

theorem case4SourceBlock0RowsPart13Item3 : case4RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart13Item3 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55 (by decide))

theorem case4SourceBlock0RowsPart13 : case4RowsForBlock0Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part13, List.all_cons, List.all_nil, case4SourceBlock0RowsPart13Item0, case4SourceBlock0RowsPart13Item1, case4SourceBlock0RowsPart13Item2, case4SourceBlock0RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart13 :
    case4RowsForBlock0Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart13Item0 (case4BoolAndTrue case4SourceBlock0KeysPart13Item1 (case4BoolAndTrue case4SourceBlock0KeysPart13Item2 (case4BoolAndTrue case4SourceBlock0KeysPart13Item3 rfl))))

private theorem case4SourceBlock0RowsPart14Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry56.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry57.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry58.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry59.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry60.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry61.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart14Item0 : case4RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart14Item0 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56 (by decide))

theorem case4SourceBlock0RowsPart14Item1 : case4RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry57 case4BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart14Item1 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry57 case4BEntryMem57 (by decide))

theorem case4SourceBlock0RowsPart14Item2 : case4RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry58 case4BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart14Item2 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry58 case4BEntryMem58 (by decide))

theorem case4SourceBlock0RowsPart14Item3 : case4RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry59 case4BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart14Item3 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry59 case4BEntryMem59 (by decide))

theorem case4SourceBlock0RowsPart14 : case4RowsForBlock0Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part14, List.all_cons, List.all_nil, case4SourceBlock0RowsPart14Item0, case4SourceBlock0RowsPart14Item1, case4SourceBlock0RowsPart14Item2, case4SourceBlock0RowsPart14Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart14 :
    case4RowsForBlock0Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart14Item0 (case4BoolAndTrue case4SourceBlock0KeysPart14Item1 (case4BoolAndTrue case4SourceBlock0KeysPart14Item2 (case4BoolAndTrue case4SourceBlock0KeysPart14Item3 rfl))))

theorem case4SourceBlock0RowsPart15Item0 : case4RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry60 case4BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart15Item0 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry60 case4BEntryMem60 (by decide))

theorem case4SourceBlock0RowsPart15Item1 : case4RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry61 case4BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart15Item1 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry61 case4BEntryMem61 (by decide))

theorem case4SourceBlock0RowsPart15Item2 : case4RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart15Item2 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock0RowsPart15Item3 : case4RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart14Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart15Item3 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock0RowsPart15 : case4RowsForBlock0Part15.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part15, List.all_cons, List.all_nil, case4SourceBlock0RowsPart15Item0, case4SourceBlock0RowsPart15Item1, case4SourceBlock0RowsPart15Item2, case4SourceBlock0RowsPart15Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart15 :
    case4RowsForBlock0Part15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart15Item0 (case4BoolAndTrue case4SourceBlock0KeysPart15Item1 (case4BoolAndTrue case4SourceBlock0KeysPart15Item2 (case4BoolAndTrue case4SourceBlock0KeysPart15Item3 rfl))))

private theorem case4SourceBlock0RowsPart16Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry67.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry71.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart16Item0 : case4RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart16Item0 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock0RowsPart16Item1 : case4RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart16Item1 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock0RowsPart16Item2 : case4RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart16Item2 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock0RowsPart16Item3 : case4RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart16Item3 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock0RowsPart16 : case4RowsForBlock0Part16.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part16, List.all_cons, List.all_nil, case4SourceBlock0RowsPart16Item0, case4SourceBlock0RowsPart16Item1, case4SourceBlock0RowsPart16Item2, case4SourceBlock0RowsPart16Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart16 :
    case4RowsForBlock0Part16.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart16Item0 (case4BoolAndTrue case4SourceBlock0KeysPart16Item1 (case4BoolAndTrue case4SourceBlock0KeysPart16Item2 (case4BoolAndTrue case4SourceBlock0KeysPart16Item3 rfl))))

theorem case4SourceBlock0RowsPart17Item0 : case4RowOk ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart17Item0 : decide (((0,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock0RowsPart17Item1 : case4RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart17Item1 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock0RowsPart17Item2 : case4RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart17Item2 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock0RowsPart17Item3 : case4RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart16Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart17Item3 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock0RowsPart17 : case4RowsForBlock0Part17.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part17, List.all_cons, List.all_nil, case4SourceBlock0RowsPart17Item0, case4SourceBlock0RowsPart17Item1, case4SourceBlock0RowsPart17Item2, case4SourceBlock0RowsPart17Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart17 :
    case4RowsForBlock0Part17.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart17Item0 (case4BoolAndTrue case4SourceBlock0KeysPart17Item1 (case4BoolAndTrue case4SourceBlock0KeysPart17Item2 (case4BoolAndTrue case4SourceBlock0KeysPart17Item3 rfl))))

private theorem case4SourceBlock0RowsPart18Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry73.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry75.2))) && (((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry77.2)) && ((sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry78.2) && (sparseRow (case4LookupBlock case4BlockCache 0) case4BEntry79.2)))) = true := by decide +kernel

theorem case4SourceBlock0RowsPart18Item0 : case4RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).1).1).1)
theorem case4SourceBlock0KeysPart18Item0 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock0RowsPart18Item1 : case4RowOk ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).1).1).2)
theorem case4SourceBlock0KeysPart18Item1 : decide (((0,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock0RowsPart18Item2 : case4RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).1).2).1)
theorem case4SourceBlock0KeysPart18Item2 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock0RowsPart18Item3 : case4RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).1).2).2)
theorem case4SourceBlock0KeysPart18Item3 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock0RowsPart18 : case4RowsForBlock0Part18.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part18, List.all_cons, List.all_nil, case4SourceBlock0RowsPart18Item0, case4SourceBlock0RowsPart18Item1, case4SourceBlock0RowsPart18Item2, case4SourceBlock0RowsPart18Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart18 :
    case4RowsForBlock0Part18.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart18Item0 (case4BoolAndTrue case4SourceBlock0KeysPart18Item1 (case4BoolAndTrue case4SourceBlock0KeysPart18Item2 (case4BoolAndTrue case4SourceBlock0KeysPart18Item3 rfl))))

theorem case4SourceBlock0RowsPart19Item0 : case4RowOk ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).2).1).1)
theorem case4SourceBlock0KeysPart19Item0 : decide (((0,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock0RowsPart19Item1 : case4RowOk ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).2).1).2)
theorem case4SourceBlock0KeysPart19Item1 : decide (((0,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock0RowsPart19Item2 : case4RowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).2).2).1)
theorem case4SourceBlock0KeysPart19Item2 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock0RowsPart19Item3 : case4RowOk ((0,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((0,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock0RowsPart18Item0_batch).2).2).2)
theorem case4SourceBlock0KeysPart19Item3 : decide (((0,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((0,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock0RowsPart19 : case4RowsForBlock0Part19.all case4RowOk = true := by
  simp only [case4RowsForBlock0Part19, List.all_cons, List.all_nil, case4SourceBlock0RowsPart19Item0, case4SourceBlock0RowsPart19Item1, case4SourceBlock0RowsPart19Item2, case4SourceBlock0RowsPart19Item3, Bool.true_and]

theorem case4SourceBlock0KeysPart19 :
    case4RowsForBlock0Part19.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((0,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((0,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock0KeysPart19Item0 (case4BoolAndTrue case4SourceBlock0KeysPart19Item1 (case4BoolAndTrue case4SourceBlock0KeysPart19Item2 (case4BoolAndTrue case4SourceBlock0KeysPart19Item3 rfl))))

theorem case4SourceBlock0Rows :
    case4RangeCheck case4ActualBlockRowsOK 0 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock0.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock0RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock0RowsPart0 p hp

theorem case4SourceBlock0Keys :
    case4RangeCheck case4ActualBlockKeysOK 0 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock0 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock0KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock0KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
