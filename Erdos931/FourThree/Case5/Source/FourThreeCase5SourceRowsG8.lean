module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock14Enum :
    case5RangeCheck case5RowBlockCheck 14 1 = true :=
  case5BoundedRows_check 14 (by decide +kernel)

private theorem case5SourceBlock14RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart0Item0 : case5RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart0Item0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock14RowsPart0Item1 : case5RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart0Item1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock14RowsPart0Item2 : case5RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart0Item2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock14RowsPart0Item3 : case5RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart0Item3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock14RowsPart0 : case5RowsForBlock14Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part0, List.all_cons, List.all_nil, case5SourceBlock14RowsPart0Item0, case5SourceBlock14RowsPart0Item1, case5SourceBlock14RowsPart0Item2, case5SourceBlock14RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart0 :
    case5RowsForBlock14Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart0Item0 (case5BoolAndTrue case5SourceBlock14KeysPart0Item1 (case5BoolAndTrue case5SourceBlock14KeysPart0Item2 (case5BoolAndTrue case5SourceBlock14KeysPart0Item3 rfl))))

theorem case5SourceBlock14RowsPart1Item0 : case5RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart1Item0 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock14RowsPart1Item1 : case5RowOk ((14,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart1Item1 : decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock14RowsPart1Item2 : case5RowOk ((14,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart1Item2 : decide (((14,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock14RowsPart1Item3 : case5RowOk ((14,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart1Item3 : decide (((14,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock14RowsPart1 : case5RowsForBlock14Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part1, List.all_cons, List.all_nil, case5SourceBlock14RowsPart1Item0, case5SourceBlock14RowsPart1Item1, case5SourceBlock14RowsPart1Item2, case5SourceBlock14RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart1 :
    case5RowsForBlock14Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart1Item0 (case5BoolAndTrue case5SourceBlock14KeysPart1Item1 (case5BoolAndTrue case5SourceBlock14KeysPart1Item2 (case5BoolAndTrue case5SourceBlock14KeysPart1Item3 rfl))))

private theorem case5SourceBlock14RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry8.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry13.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry15.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry16.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry17.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart2Item0 : case5RowOk ((14,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart2Item0 : decide (((14,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8 (by decide))

theorem case5SourceBlock14RowsPart2Item1 : case5RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart2Item1 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock14RowsPart2Item2 : case5RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart2Item2 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock14RowsPart2Item3 : case5RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart2Item3 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock14RowsPart2 : case5RowsForBlock14Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part2, List.all_cons, List.all_nil, case5SourceBlock14RowsPart2Item0, case5SourceBlock14RowsPart2Item1, case5SourceBlock14RowsPart2Item2, case5SourceBlock14RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart2 :
    case5RowsForBlock14Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart2Item0 (case5BoolAndTrue case5SourceBlock14KeysPart2Item1 (case5BoolAndTrue case5SourceBlock14KeysPart2Item2 (case5BoolAndTrue case5SourceBlock14KeysPart2Item3 rfl))))

theorem case5SourceBlock14RowsPart3Item0 : case5RowOk ((14,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart3Item0 : decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock14RowsPart3Item1 : case5RowOk ((14,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart3Item1 : decide (((14,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock14RowsPart3Item2 : case5RowOk ((14,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart3Item2 : decide (((14,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock14RowsPart3Item3 : case5RowOk ((14,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart3Item3 : decide (((14,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17 (by decide))

theorem case5SourceBlock14RowsPart3 : case5RowsForBlock14Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part3, List.all_cons, List.all_nil, case5SourceBlock14RowsPart3Item0, case5SourceBlock14RowsPart3Item1, case5SourceBlock14RowsPart3Item2, case5SourceBlock14RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart3 :
    case5RowsForBlock14Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart3Item0 (case5BoolAndTrue case5SourceBlock14KeysPart3Item1 (case5BoolAndTrue case5SourceBlock14KeysPart3Item2 (case5BoolAndTrue case5SourceBlock14KeysPart3Item3 rfl))))

private theorem case5SourceBlock14RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry23.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry24.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry27.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry28.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry29.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart4Item0 : case5RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart4Item0 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock14RowsPart4Item1 : case5RowOk ((14,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart4Item1 : decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock14RowsPart4Item2 : case5RowOk ((14,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart4Item2 : decide (((14,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock14RowsPart4Item3 : case5RowOk ((14,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart4Item3 : decide (((14,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock14RowsPart4 : case5RowsForBlock14Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part4, List.all_cons, List.all_nil, case5SourceBlock14RowsPart4Item0, case5SourceBlock14RowsPart4Item1, case5SourceBlock14RowsPart4Item2, case5SourceBlock14RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart4 :
    case5RowsForBlock14Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart4Item0 (case5BoolAndTrue case5SourceBlock14KeysPart4Item1 (case5BoolAndTrue case5SourceBlock14KeysPart4Item2 (case5BoolAndTrue case5SourceBlock14KeysPart4Item3 rfl))))

theorem case5SourceBlock14RowsPart5Item0 : case5RowOk ((14,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart5Item0 : decide (((14,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24 (by decide))

theorem case5SourceBlock14RowsPart5Item1 : case5RowOk ((14,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart5Item1 : decide (((14,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock14RowsPart5Item2 : case5RowOk ((14,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart5Item2 : decide (((14,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock14RowsPart5Item3 : case5RowOk ((14,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart5Item3 : decide (((14,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29 (by decide))

theorem case5SourceBlock14RowsPart5 : case5RowsForBlock14Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part5, List.all_cons, List.all_nil, case5SourceBlock14RowsPart5Item0, case5SourceBlock14RowsPart5Item1, case5SourceBlock14RowsPart5Item2, case5SourceBlock14RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart5 :
    case5RowsForBlock14Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart5Item0 (case5BoolAndTrue case5SourceBlock14KeysPart5Item1 (case5BoolAndTrue case5SourceBlock14KeysPart5Item2 (case5BoolAndTrue case5SourceBlock14KeysPart5Item3 rfl))))

private theorem case5SourceBlock14RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry32.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry36.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry37.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry38.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry39.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry40.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry41.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry44.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart6Item0 : case5RowOk ((14,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart6Item0 : decide (((14,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32 (by decide))

theorem case5SourceBlock14RowsPart6Item1 : case5RowOk ((14,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart6Item1 : decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock14RowsPart6Item2 : case5RowOk ((14,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart6Item2 : decide (((14,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock14RowsPart6Item3 : case5RowOk ((14,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart6Item3 : decide (((14,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock14RowsPart6 : case5RowsForBlock14Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part6, List.all_cons, List.all_nil, case5SourceBlock14RowsPart6Item0, case5SourceBlock14RowsPart6Item1, case5SourceBlock14RowsPart6Item2, case5SourceBlock14RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart6 :
    case5RowsForBlock14Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart6Item0 (case5BoolAndTrue case5SourceBlock14KeysPart6Item1 (case5BoolAndTrue case5SourceBlock14KeysPart6Item2 (case5BoolAndTrue case5SourceBlock14KeysPart6Item3 rfl))))

theorem case5SourceBlock14RowsPart7Item0 : case5RowOk ((14,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart7Item0 : decide (((14,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock14RowsPart7Item1 : case5RowOk ((14,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart7Item1 : decide (((14,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40 (by decide))

theorem case5SourceBlock14RowsPart7Item2 : case5RowOk ((14,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart7Item2 : decide (((14,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41 (by decide))

theorem case5SourceBlock14RowsPart7Item3 : case5RowOk ((14,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart7Item3 : decide (((14,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock14RowsPart7 : case5RowsForBlock14Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part7, List.all_cons, List.all_nil, case5SourceBlock14RowsPart7Item0, case5SourceBlock14RowsPart7Item1, case5SourceBlock14RowsPart7Item2, case5SourceBlock14RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart7 :
    case5RowsForBlock14Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart7Item0 (case5BoolAndTrue case5SourceBlock14KeysPart7Item1 (case5BoolAndTrue case5SourceBlock14KeysPart7Item2 (case5BoolAndTrue case5SourceBlock14KeysPart7Item3 rfl))))

private theorem case5SourceBlock14RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry45.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry46.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry47.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry50.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry51.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry56.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry57.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry58.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart8Item0 : case5RowOk ((14,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart8Item0 : decide (((14,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock14RowsPart8Item1 : case5RowOk ((14,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart8Item1 : decide (((14,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46 (by decide))

theorem case5SourceBlock14RowsPart8Item2 : case5RowOk ((14,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart8Item2 : decide (((14,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47 (by decide))

theorem case5SourceBlock14RowsPart8Item3 : case5RowOk ((14,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart8Item3 : decide (((14,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50 (by decide))

theorem case5SourceBlock14RowsPart8 : case5RowsForBlock14Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part8, List.all_cons, List.all_nil, case5SourceBlock14RowsPart8Item0, case5SourceBlock14RowsPart8Item1, case5SourceBlock14RowsPart8Item2, case5SourceBlock14RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart8 :
    case5RowsForBlock14Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart8Item0 (case5BoolAndTrue case5SourceBlock14KeysPart8Item1 (case5BoolAndTrue case5SourceBlock14KeysPart8Item2 (case5BoolAndTrue case5SourceBlock14KeysPart8Item3 rfl))))

theorem case5SourceBlock14RowsPart9Item0 : case5RowOk ((14,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart9Item0 : decide (((14,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51 (by decide))

theorem case5SourceBlock14RowsPart9Item1 : case5RowOk ((14,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart9Item1 : decide (((14,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56 (by decide))

theorem case5SourceBlock14RowsPart9Item2 : case5RowOk ((14,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart9Item2 : decide (((14,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57 (by decide))

theorem case5SourceBlock14RowsPart9Item3 : case5RowOk ((14,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart9Item3 : decide (((14,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58 (by decide))

theorem case5SourceBlock14RowsPart9 : case5RowsForBlock14Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part9, List.all_cons, List.all_nil, case5SourceBlock14RowsPart9Item0, case5SourceBlock14RowsPart9Item1, case5SourceBlock14RowsPart9Item2, case5SourceBlock14RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart9 :
    case5RowsForBlock14Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart9Item0 (case5BoolAndTrue case5SourceBlock14KeysPart9Item1 (case5BoolAndTrue case5SourceBlock14KeysPart9Item2 (case5BoolAndTrue case5SourceBlock14KeysPart9Item3 rfl))))

private theorem case5SourceBlock14RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry61.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry67.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry68.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry69.2))) && (((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry74.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry90.2)))) = true := by decide +kernel

theorem case5SourceBlock14RowsPart10Item0 : case5RowOk ((14,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock14KeysPart10Item0 : decide (((14,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61 (by decide))

theorem case5SourceBlock14RowsPart10Item1 : case5RowOk ((14,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock14KeysPart10Item1 : decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock14RowsPart10Item2 : case5RowOk ((14,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock14KeysPart10Item2 : decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock14RowsPart10Item3 : case5RowOk ((14,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock14KeysPart10Item3 : decide (((14,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock14RowsPart10 : case5RowsForBlock14Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part10, List.all_cons, List.all_nil, case5SourceBlock14RowsPart10Item0, case5SourceBlock14RowsPart10Item1, case5SourceBlock14RowsPart10Item2, case5SourceBlock14RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart10 :
    case5RowsForBlock14Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart10Item0 (case5BoolAndTrue case5SourceBlock14KeysPart10Item1 (case5BoolAndTrue case5SourceBlock14KeysPart10Item2 (case5BoolAndTrue case5SourceBlock14KeysPart10Item3 rfl))))

theorem case5SourceBlock14RowsPart11Item0 : case5RowOk ((14,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock14KeysPart11Item0 : decide (((14,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock14RowsPart11Item1 : case5RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock14KeysPart11Item1 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock14RowsPart11Item2 : case5RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock14KeysPart11Item2 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock14RowsPart11Item3 : case5RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock14RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock14KeysPart11Item3 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock14RowsPart11 : case5RowsForBlock14Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part11, List.all_cons, List.all_nil, case5SourceBlock14RowsPart11Item0, case5SourceBlock14RowsPart11Item1, case5SourceBlock14RowsPart11Item2, case5SourceBlock14RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock14KeysPart11 :
    case5RowsForBlock14Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart11Item0 (case5BoolAndTrue case5SourceBlock14KeysPart11Item1 (case5BoolAndTrue case5SourceBlock14KeysPart11Item2 (case5BoolAndTrue case5SourceBlock14KeysPart11Item3 rfl))))

private theorem case5SourceBlock14RowsPart12Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 14) case5BEntry93.2) = true := by decide +kernel

theorem case5SourceBlock14RowsPart12Item0 : case5RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero case5SourceBlock14RowsPart12Item0_batch)
theorem case5SourceBlock14KeysPart12Item0 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock14RowsPart12 : case5RowsForBlock14Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock14Part12, List.all_cons, List.all_nil, case5SourceBlock14RowsPart12Item0, Bool.true_and]

theorem case5SourceBlock14KeysPart12 :
    case5RowsForBlock14Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock14KeysPart12Item0 rfl)

theorem case5SourceBlock14Rows :
    case5RangeCheck case5ActualBlockRowsOK 14 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock14.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock14RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock14RowsPart0 p hp

theorem case5SourceBlock14Keys :
    case5RangeCheck case5ActualBlockKeysOK 14 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock14KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock14KeysPart0 p hp


theorem case5SourceBlock15Enum :
    case5RangeCheck case5RowBlockCheck 15 1 = true :=
  case5BoundedRows_check 15 (by decide +kernel)

private theorem case5SourceBlock15RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry11.2)))) = true := by decide +kernel

theorem case5SourceBlock15RowsPart0Item0 : case5RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock15KeysPart0Item0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock15RowsPart0Item1 : case5RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock15KeysPart0Item1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock15RowsPart0Item2 : case5RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock15KeysPart0Item2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock15RowsPart0Item3 : case5RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock15KeysPart0Item3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock15RowsPart0 : case5RowsForBlock15Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part0, List.all_cons, List.all_nil, case5SourceBlock15RowsPart0Item0, case5SourceBlock15RowsPart0Item1, case5SourceBlock15RowsPart0Item2, case5SourceBlock15RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart0 :
    case5RowsForBlock15Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart0Item0 (case5BoolAndTrue case5SourceBlock15KeysPart0Item1 (case5BoolAndTrue case5SourceBlock15KeysPart0Item2 (case5BoolAndTrue case5SourceBlock15KeysPart0Item3 rfl))))

theorem case5SourceBlock15RowsPart1Item0 : case5RowOk ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock15KeysPart1Item0 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock15RowsPart1Item1 : case5RowOk ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock15KeysPart1Item1 : decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock15RowsPart1Item2 : case5RowOk ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock15KeysPart1Item2 : decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock15RowsPart1Item3 : case5RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock15KeysPart1Item3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock15RowsPart1 : case5RowsForBlock15Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part1, List.all_cons, List.all_nil, case5SourceBlock15RowsPart1Item0, case5SourceBlock15RowsPart1Item1, case5SourceBlock15RowsPart1Item2, case5SourceBlock15RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart1 :
    case5RowsForBlock15Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart1Item0 (case5BoolAndTrue case5SourceBlock15KeysPart1Item1 (case5BoolAndTrue case5SourceBlock15KeysPart1Item2 (case5BoolAndTrue case5SourceBlock15KeysPart1Item3 rfl))))

private theorem case5SourceBlock15RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry13.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry15.2))) && (((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry27.2)))) = true := by decide +kernel

theorem case5SourceBlock15RowsPart2Item0 : case5RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock15KeysPart2Item0 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock15RowsPart2Item1 : case5RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock15KeysPart2Item1 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock15RowsPart2Item2 : case5RowOk ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock15KeysPart2Item2 : decide (((15,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock15RowsPart2Item3 : case5RowOk ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock15KeysPart2Item3 : decide (((15,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock15RowsPart2 : case5RowsForBlock15Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part2, List.all_cons, List.all_nil, case5SourceBlock15RowsPart2Item0, case5SourceBlock15RowsPart2Item1, case5SourceBlock15RowsPart2Item2, case5SourceBlock15RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart2 :
    case5RowsForBlock15Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart2Item0 (case5BoolAndTrue case5SourceBlock15KeysPart2Item1 (case5BoolAndTrue case5SourceBlock15KeysPart2Item2 (case5BoolAndTrue case5SourceBlock15KeysPart2Item3 rfl))))

theorem case5SourceBlock15RowsPart3Item0 : case5RowOk ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock15KeysPart3Item0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock15RowsPart3Item1 : case5RowOk ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock15KeysPart3Item1 : decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock15RowsPart3Item2 : case5RowOk ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock15KeysPart3Item2 : decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock15RowsPart3Item3 : case5RowOk ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock15KeysPart3Item3 : decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock15RowsPart3 : case5RowsForBlock15Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part3, List.all_cons, List.all_nil, case5SourceBlock15RowsPart3Item0, case5SourceBlock15RowsPart3Item1, case5SourceBlock15RowsPart3Item2, case5SourceBlock15RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart3 :
    case5RowsForBlock15Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart3Item0 (case5BoolAndTrue case5SourceBlock15KeysPart3Item1 (case5BoolAndTrue case5SourceBlock15KeysPart3Item2 (case5BoolAndTrue case5SourceBlock15KeysPart3Item3 rfl))))

private theorem case5SourceBlock15RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry67.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry88.2))) && (((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry90.2)) && ((sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock15RowsPart4Item0 : case5RowOk ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock15KeysPart4Item0 : decide (((15,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock15RowsPart4Item1 : case5RowOk ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock15KeysPart4Item1 : decide (((15,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock15RowsPart4Item2 : case5RowOk ((15,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock15KeysPart4Item2 : decide (((15,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock15RowsPart4Item3 : case5RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock15KeysPart4Item3 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock15RowsPart4 : case5RowsForBlock15Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part4, List.all_cons, List.all_nil, case5SourceBlock15RowsPart4Item0, case5SourceBlock15RowsPart4Item1, case5SourceBlock15RowsPart4Item2, case5SourceBlock15RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart4 :
    case5RowsForBlock15Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart4Item0 (case5BoolAndTrue case5SourceBlock15KeysPart4Item1 (case5BoolAndTrue case5SourceBlock15KeysPart4Item2 (case5BoolAndTrue case5SourceBlock15KeysPart4Item3 rfl))))

theorem case5SourceBlock15RowsPart5Item0 : case5RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock15KeysPart5Item0 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock15RowsPart5Item1 : case5RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock15KeysPart5Item1 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock15RowsPart5Item2 : case5RowOk ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock15KeysPart5Item2 : decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock15RowsPart5Item3 : case5RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock15RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock15KeysPart5Item3 : decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock15RowsPart5 : case5RowsForBlock15Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part5, List.all_cons, List.all_nil, case5SourceBlock15RowsPart5Item0, case5SourceBlock15RowsPart5Item1, case5SourceBlock15RowsPart5Item2, case5SourceBlock15RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock15KeysPart5 :
    case5RowsForBlock15Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart5Item0 (case5BoolAndTrue case5SourceBlock15KeysPart5Item1 (case5BoolAndTrue case5SourceBlock15KeysPart5Item2 (case5BoolAndTrue case5SourceBlock15KeysPart5Item3 rfl))))

private theorem case5SourceBlock15RowsPart6Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 15) case5BEntry94.2) = true := by decide +kernel

theorem case5SourceBlock15RowsPart6Item0 : case5RowOk ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero case5SourceBlock15RowsPart6Item0_batch)
theorem case5SourceBlock15KeysPart6Item0 : decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock15RowsPart6 : case5RowsForBlock15Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock15Part6, List.all_cons, List.all_nil, case5SourceBlock15RowsPart6Item0, Bool.true_and]

theorem case5SourceBlock15KeysPart6 :
    case5RowsForBlock15Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock15KeysPart6Item0 rfl)

theorem case5SourceBlock15Rows :
    case5RangeCheck case5ActualBlockRowsOK 15 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock15.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock15RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock15RowsPart0 p hp

theorem case5SourceBlock15Keys :
    case5RangeCheck case5ActualBlockKeysOK 15 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock15KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock15KeysPart0 p hp


theorem case5SourceBlock16Enum :
    case5RangeCheck case5RowBlockCheck 16 1 = true :=
  case5BoundedRows_check 16 (by decide +kernel)

private theorem case5SourceBlock16RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry13.2)))) = true := by decide +kernel

theorem case5SourceBlock16RowsPart0Item0 : case5RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock16KeysPart0Item0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock16RowsPart0Item1 : case5RowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock16KeysPart0Item1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock16RowsPart0Item2 : case5RowOk ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock16KeysPart0Item2 : decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock16RowsPart0Item3 : case5RowOk ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock16KeysPart0Item3 : decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock16RowsPart0 : case5RowsForBlock16Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock16Part0, List.all_cons, List.all_nil, case5SourceBlock16RowsPart0Item0, case5SourceBlock16RowsPart0Item1, case5SourceBlock16RowsPart0Item2, case5SourceBlock16RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock16KeysPart0 :
    case5RowsForBlock16Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock16KeysPart0Item0 (case5BoolAndTrue case5SourceBlock16KeysPart0Item1 (case5BoolAndTrue case5SourceBlock16KeysPart0Item2 (case5BoolAndTrue case5SourceBlock16KeysPart0Item3 rfl))))

theorem case5SourceBlock16RowsPart1Item0 : case5RowOk ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock16KeysPart1Item0 : decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock16RowsPart1Item1 : case5RowOk ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock16KeysPart1Item1 : decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock16RowsPart1Item2 : case5RowOk ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock16KeysPart1Item2 : decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock16RowsPart1Item3 : case5RowOk ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock16KeysPart1Item3 : decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock16RowsPart1 : case5RowsForBlock16Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock16Part1, List.all_cons, List.all_nil, case5SourceBlock16RowsPart1Item0, case5SourceBlock16RowsPart1Item1, case5SourceBlock16RowsPart1Item2, case5SourceBlock16RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock16KeysPart1 :
    case5RowsForBlock16Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock16KeysPart1Item0 (case5BoolAndTrue case5SourceBlock16KeysPart1Item1 (case5BoolAndTrue case5SourceBlock16KeysPart1Item2 (case5BoolAndTrue case5SourceBlock16KeysPart1Item3 rfl))))

private theorem case5SourceBlock16RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry90.2))) && (((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry92.2)) && ((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock16RowsPart2Item0 : case5RowOk ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock16KeysPart2Item0 : decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock16RowsPart2Item1 : case5RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock16KeysPart2Item1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock16RowsPart2Item2 : case5RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock16KeysPart2Item2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock16RowsPart2Item3 : case5RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock16KeysPart2Item3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock16RowsPart2 : case5RowsForBlock16Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock16Part2, List.all_cons, List.all_nil, case5SourceBlock16RowsPart2Item0, case5SourceBlock16RowsPart2Item1, case5SourceBlock16RowsPart2Item2, case5SourceBlock16RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock16KeysPart2 :
    case5RowsForBlock16Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock16KeysPart2Item0 (case5BoolAndTrue case5SourceBlock16KeysPart2Item1 (case5BoolAndTrue case5SourceBlock16KeysPart2Item2 (case5BoolAndTrue case5SourceBlock16KeysPart2Item3 rfl))))

theorem case5SourceBlock16RowsPart3Item0 : case5RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock16KeysPart3Item0 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock16RowsPart3Item1 : case5RowOk ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock16KeysPart3Item1 : decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock16RowsPart3Item2 : case5RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock16KeysPart3Item2 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock16RowsPart3Item3 : case5RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock16RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock16KeysPart3Item3 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock16RowsPart3 : case5RowsForBlock16Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock16Part3, List.all_cons, List.all_nil, case5SourceBlock16RowsPart3Item0, case5SourceBlock16RowsPart3Item1, case5SourceBlock16RowsPart3Item2, case5SourceBlock16RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock16KeysPart3 :
    case5RowsForBlock16Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock16KeysPart3Item0 (case5BoolAndTrue case5SourceBlock16KeysPart3Item1 (case5BoolAndTrue case5SourceBlock16KeysPart3Item2 (case5BoolAndTrue case5SourceBlock16KeysPart3Item3 rfl))))

private theorem case5SourceBlock16RowsPart4Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 16) case5BEntry96.2)) = true := by decide +kernel

theorem case5SourceBlock16RowsPart4Item0 : case5RowOk ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock16RowsPart4Item0_batch).1)
theorem case5SourceBlock16KeysPart4Item0 : decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock16RowsPart4Item1 : case5RowOk ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock16RowsPart4Item0_batch).2)
theorem case5SourceBlock16KeysPart4Item1 : decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock16RowsPart4 : case5RowsForBlock16Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock16Part4, List.all_cons, List.all_nil, case5SourceBlock16RowsPart4Item0, case5SourceBlock16RowsPart4Item1, Bool.true_and]

theorem case5SourceBlock16KeysPart4 :
    case5RowsForBlock16Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock16KeysPart4Item0 (case5BoolAndTrue case5SourceBlock16KeysPart4Item1 rfl))

theorem case5SourceBlock16Rows :
    case5RangeCheck case5ActualBlockRowsOK 16 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock16.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock16RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock16RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock16RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock16RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock16RowsPart0 p hp

theorem case5SourceBlock16Keys :
    case5RangeCheck case5ActualBlockKeysOK 16 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock16 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock16KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock16KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock16KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock16KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock16KeysPart0 p hp


theorem case5SourceBlock17Enum :
    case5RangeCheck case5RowBlockCheck 17 1 = true :=
  case5BoundedRows_check 17 (by decide +kernel)

private theorem case5SourceBlock17RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry11.2))) && (((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry91.2)))) = true := by decide +kernel

theorem case5SourceBlock17RowsPart0Item0 : case5RowOk ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock17KeysPart0Item0 : decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock17RowsPart0Item1 : case5RowOk ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock17KeysPart0Item1 : decide (((17,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock17RowsPart0Item2 : case5RowOk ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock17KeysPart0Item2 : decide (((17,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock17RowsPart0Item3 : case5RowOk ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock17KeysPart0Item3 : decide (((17,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock17RowsPart0 : case5RowsForBlock17Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock17Part0, List.all_cons, List.all_nil, case5SourceBlock17RowsPart0Item0, case5SourceBlock17RowsPart0Item1, case5SourceBlock17RowsPart0Item2, case5SourceBlock17RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock17KeysPart0 :
    case5RowsForBlock17Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock17KeysPart0Item0 (case5BoolAndTrue case5SourceBlock17KeysPart0Item1 (case5BoolAndTrue case5SourceBlock17KeysPart0Item2 (case5BoolAndTrue case5SourceBlock17KeysPart0Item3 rfl))))

theorem case5SourceBlock17RowsPart1Item0 : case5RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock17KeysPart1Item0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock17RowsPart1Item1 : case5RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock17KeysPart1Item1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock17RowsPart1Item2 : case5RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock17KeysPart1Item2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock17RowsPart1Item3 : case5RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock17KeysPart1Item3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock17RowsPart1 : case5RowsForBlock17Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock17Part1, List.all_cons, List.all_nil, case5SourceBlock17RowsPart1Item0, case5SourceBlock17RowsPart1Item1, case5SourceBlock17RowsPart1Item2, case5SourceBlock17RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock17KeysPart1 :
    case5RowsForBlock17Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock17KeysPart1Item0 (case5BoolAndTrue case5SourceBlock17KeysPart1Item1 (case5BoolAndTrue case5SourceBlock17KeysPart1Item2 (case5BoolAndTrue case5SourceBlock17KeysPart1Item3 rfl))))

private theorem case5SourceBlock17RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry94.2))) && (((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 17) case5BEntry100.2)))) = true := by decide +kernel

theorem case5SourceBlock17RowsPart2Item0 : case5RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock17KeysPart2Item0 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock17RowsPart2Item1 : case5RowOk ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock17KeysPart2Item1 : decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock17RowsPart2Item2 : case5RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock17KeysPart2Item2 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock17RowsPart2Item3 : case5RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock17KeysPart2Item3 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock17RowsPart2 : case5RowsForBlock17Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock17Part2, List.all_cons, List.all_nil, case5SourceBlock17RowsPart2Item0, case5SourceBlock17RowsPart2Item1, case5SourceBlock17RowsPart2Item2, case5SourceBlock17RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock17KeysPart2 :
    case5RowsForBlock17Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock17KeysPart2Item0 (case5BoolAndTrue case5SourceBlock17KeysPart2Item1 (case5BoolAndTrue case5SourceBlock17KeysPart2Item2 (case5BoolAndTrue case5SourceBlock17KeysPart2Item3 rfl))))

theorem case5SourceBlock17RowsPart3Item0 : case5RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock17KeysPart3Item0 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock17RowsPart3Item1 : case5RowOk ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock17KeysPart3Item1 : decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock17RowsPart3Item2 : case5RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock17KeysPart3Item2 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock17RowsPart3Item3 : case5RowOk ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock17RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock17KeysPart3Item3 : decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock17RowsPart3 : case5RowsForBlock17Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock17Part3, List.all_cons, List.all_nil, case5SourceBlock17RowsPart3Item0, case5SourceBlock17RowsPart3Item1, case5SourceBlock17RowsPart3Item2, case5SourceBlock17RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock17KeysPart3 :
    case5RowsForBlock17Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock17KeysPart3Item0 (case5BoolAndTrue case5SourceBlock17KeysPart3Item1 (case5BoolAndTrue case5SourceBlock17KeysPart3Item2 (case5BoolAndTrue case5SourceBlock17KeysPart3Item3 rfl))))

theorem case5SourceBlock17Rows :
    case5RangeCheck case5ActualBlockRowsOK 17 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock17.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock17RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock17RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock17RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock17RowsPart0 p hp

theorem case5SourceBlock17Keys :
    case5RangeCheck case5ActualBlockKeysOK 17 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock17.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock17 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock17KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock17KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock17KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock17KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
