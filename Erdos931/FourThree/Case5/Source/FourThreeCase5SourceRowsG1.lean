module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock1Enum :
    case5RangeCheck case5RowBlockCheck 1 1 = true :=
  case5BoundedRows_check 1 (by decide +kernel)

private theorem case5SourceBlock1RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart0Item0 : case5RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart0Item0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock1RowsPart0Item1 : case5RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart0Item1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock1RowsPart0Item2 : case5RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart0Item2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock1RowsPart0Item3 : case5RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart0Item3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock1RowsPart0 : case5RowsForBlock1Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part0, List.all_cons, List.all_nil, case5SourceBlock1RowsPart0Item0, case5SourceBlock1RowsPart0Item1, case5SourceBlock1RowsPart0Item2, case5SourceBlock1RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart0 :
    case5RowsForBlock1Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart0Item0 (case5BoolAndTrue case5SourceBlock1KeysPart0Item1 (case5BoolAndTrue case5SourceBlock1KeysPart0Item2 (case5BoolAndTrue case5SourceBlock1KeysPart0Item3 rfl))))

theorem case5SourceBlock1RowsPart1Item0 : case5RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart1Item0 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock1RowsPart1Item1 : case5RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart1Item1 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock1RowsPart1Item2 : case5RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart1Item2 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock1RowsPart1Item3 : case5RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart1Item3 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock1RowsPart1 : case5RowsForBlock1Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part1, List.all_cons, List.all_nil, case5SourceBlock1RowsPart1Item0, case5SourceBlock1RowsPart1Item1, case5SourceBlock1RowsPart1Item2, case5SourceBlock1RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart1 :
    case5RowsForBlock1Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart1Item0 (case5BoolAndTrue case5SourceBlock1KeysPart1Item1 (case5BoolAndTrue case5SourceBlock1KeysPart1Item2 (case5BoolAndTrue case5SourceBlock1KeysPart1Item3 rfl))))

private theorem case5SourceBlock1RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry8.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry13.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry15.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry16.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry17.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart2Item0 : case5RowOk ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart2Item0 : decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8 (by decide))

theorem case5SourceBlock1RowsPart2Item1 : case5RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart2Item1 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock1RowsPart2Item2 : case5RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart2Item2 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock1RowsPart2Item3 : case5RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart2Item3 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock1RowsPart2 : case5RowsForBlock1Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part2, List.all_cons, List.all_nil, case5SourceBlock1RowsPart2Item0, case5SourceBlock1RowsPart2Item1, case5SourceBlock1RowsPart2Item2, case5SourceBlock1RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart2 :
    case5RowsForBlock1Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart2Item0 (case5BoolAndTrue case5SourceBlock1KeysPart2Item1 (case5BoolAndTrue case5SourceBlock1KeysPart2Item2 (case5BoolAndTrue case5SourceBlock1KeysPart2Item3 rfl))))

theorem case5SourceBlock1RowsPart3Item0 : case5RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart3Item0 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock1RowsPart3Item1 : case5RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart3Item1 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock1RowsPart3Item2 : case5RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart3Item2 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock1RowsPart3Item3 : case5RowOk ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart3Item3 : decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17 (by decide))

theorem case5SourceBlock1RowsPart3 : case5RowsForBlock1Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part3, List.all_cons, List.all_nil, case5SourceBlock1RowsPart3Item0, case5SourceBlock1RowsPart3Item1, case5SourceBlock1RowsPart3Item2, case5SourceBlock1RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart3 :
    case5RowsForBlock1Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart3Item0 (case5BoolAndTrue case5SourceBlock1KeysPart3Item1 (case5BoolAndTrue case5SourceBlock1KeysPart3Item2 (case5BoolAndTrue case5SourceBlock1KeysPart3Item3 rfl))))

private theorem case5SourceBlock1RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry23.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry24.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry27.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry28.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry29.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart4Item0 : case5RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart4Item0 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock1RowsPart4Item1 : case5RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart4Item1 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock1RowsPart4Item2 : case5RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart4Item2 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock1RowsPart4Item3 : case5RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart4Item3 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock1RowsPart4 : case5RowsForBlock1Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part4, List.all_cons, List.all_nil, case5SourceBlock1RowsPart4Item0, case5SourceBlock1RowsPart4Item1, case5SourceBlock1RowsPart4Item2, case5SourceBlock1RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart4 :
    case5RowsForBlock1Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart4Item0 (case5BoolAndTrue case5SourceBlock1KeysPart4Item1 (case5BoolAndTrue case5SourceBlock1KeysPart4Item2 (case5BoolAndTrue case5SourceBlock1KeysPart4Item3 rfl))))

theorem case5SourceBlock1RowsPart5Item0 : case5RowOk ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart5Item0 : decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24 (by decide))

theorem case5SourceBlock1RowsPart5Item1 : case5RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart5Item1 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock1RowsPart5Item2 : case5RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart5Item2 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock1RowsPart5Item3 : case5RowOk ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart5Item3 : decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29 (by decide))

theorem case5SourceBlock1RowsPart5 : case5RowsForBlock1Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part5, List.all_cons, List.all_nil, case5SourceBlock1RowsPart5Item0, case5SourceBlock1RowsPart5Item1, case5SourceBlock1RowsPart5Item2, case5SourceBlock1RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart5 :
    case5RowsForBlock1Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart5Item0 (case5BoolAndTrue case5SourceBlock1KeysPart5Item1 (case5BoolAndTrue case5SourceBlock1KeysPart5Item2 (case5BoolAndTrue case5SourceBlock1KeysPart5Item3 rfl))))

private theorem case5SourceBlock1RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry32.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry36.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry37.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry38.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry39.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry44.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry45.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry67.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart6Item0 : case5RowOk ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart6Item0 : decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32 (by decide))

theorem case5SourceBlock1RowsPart6Item1 : case5RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart6Item1 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock1RowsPart6Item2 : case5RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart6Item2 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock1RowsPart6Item3 : case5RowOk ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart6Item3 : decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock1RowsPart6 : case5RowsForBlock1Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part6, List.all_cons, List.all_nil, case5SourceBlock1RowsPart6Item0, case5SourceBlock1RowsPart6Item1, case5SourceBlock1RowsPart6Item2, case5SourceBlock1RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart6 :
    case5RowsForBlock1Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart6Item0 (case5BoolAndTrue case5SourceBlock1KeysPart6Item1 (case5BoolAndTrue case5SourceBlock1KeysPart6Item2 (case5BoolAndTrue case5SourceBlock1KeysPart6Item3 rfl))))

theorem case5SourceBlock1RowsPart7Item0 : case5RowOk ((1,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart7Item0 : decide (((1,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock1RowsPart7Item1 : case5RowOk ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart7Item1 : decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock1RowsPart7Item2 : case5RowOk ((1,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart7Item2 : decide (((1,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock1RowsPart7Item3 : case5RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart7Item3 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock1RowsPart7 : case5RowsForBlock1Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part7, List.all_cons, List.all_nil, case5SourceBlock1RowsPart7Item0, case5SourceBlock1RowsPart7Item1, case5SourceBlock1RowsPart7Item2, case5SourceBlock1RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart7 :
    case5RowsForBlock1Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart7Item0 (case5BoolAndTrue case5SourceBlock1KeysPart7Item1 (case5BoolAndTrue case5SourceBlock1KeysPart7Item2 (case5BoolAndTrue case5SourceBlock1KeysPart7Item3 rfl))))

private theorem case5SourceBlock1RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry68.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry69.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry70.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry71.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry74.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry75.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry76.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry79.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart8Item0 : case5RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart8Item0 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock1RowsPart8Item1 : case5RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart8Item1 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock1RowsPart8Item2 : case5RowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart8Item2 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70 (by decide))

theorem case5SourceBlock1RowsPart8Item3 : case5RowOk ((1,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart8Item3 : decide (((1,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71 (by decide))

theorem case5SourceBlock1RowsPart8 : case5RowsForBlock1Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part8, List.all_cons, List.all_nil, case5SourceBlock1RowsPart8Item0, case5SourceBlock1RowsPart8Item1, case5SourceBlock1RowsPart8Item2, case5SourceBlock1RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart8 :
    case5RowsForBlock1Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart8Item0 (case5BoolAndTrue case5SourceBlock1KeysPart8Item1 (case5BoolAndTrue case5SourceBlock1KeysPart8Item2 (case5BoolAndTrue case5SourceBlock1KeysPart8Item3 rfl))))

theorem case5SourceBlock1RowsPart9Item0 : case5RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart9Item0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock1RowsPart9Item1 : case5RowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart9Item1 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75 (by decide))

theorem case5SourceBlock1RowsPart9Item2 : case5RowOk ((1,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart9Item2 : decide (((1,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76 (by decide))

theorem case5SourceBlock1RowsPart9Item3 : case5RowOk ((1,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart9Item3 : decide (((1,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79 (by decide))

theorem case5SourceBlock1RowsPart9 : case5RowsForBlock1Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part9, List.all_cons, List.all_nil, case5SourceBlock1RowsPart9Item0, case5SourceBlock1RowsPart9Item1, case5SourceBlock1RowsPart9Item2, case5SourceBlock1RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart9 :
    case5RowsForBlock1Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart9Item0 (case5BoolAndTrue case5SourceBlock1KeysPart9Item1 (case5BoolAndTrue case5SourceBlock1KeysPart9Item2 (case5BoolAndTrue case5SourceBlock1KeysPart9Item3 rfl))))

private theorem case5SourceBlock1RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry84.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry90.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry92.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry98.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart10Item0 : case5RowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry84 case5BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock1KeysPart10Item0 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry84 case5BEntryMem84 (by decide))

theorem case5SourceBlock1RowsPart10Item1 : case5RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock1KeysPart10Item1 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock1RowsPart10Item2 : case5RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart10Item2 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock1RowsPart10Item3 : case5RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart10Item3 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock1RowsPart10 : case5RowsForBlock1Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part10, List.all_cons, List.all_nil, case5SourceBlock1RowsPart10Item0, case5SourceBlock1RowsPart10Item1, case5SourceBlock1RowsPart10Item2, case5SourceBlock1RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart10 :
    case5RowsForBlock1Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart10Item0 (case5BoolAndTrue case5SourceBlock1KeysPart10Item1 (case5BoolAndTrue case5SourceBlock1KeysPart10Item2 (case5BoolAndTrue case5SourceBlock1KeysPart10Item3 rfl))))

theorem case5SourceBlock1RowsPart11Item0 : case5RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart11Item0 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock1RowsPart11Item1 : case5RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart11Item1 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock1RowsPart11Item2 : case5RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart11Item2 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock1RowsPart11Item3 : case5RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart11Item3 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock1RowsPart11 : case5RowsForBlock1Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part11, List.all_cons, List.all_nil, case5SourceBlock1RowsPart11Item0, case5SourceBlock1RowsPart11Item1, case5SourceBlock1RowsPart11Item2, case5SourceBlock1RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart11 :
    case5RowsForBlock1Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart11Item0 (case5BoolAndTrue case5SourceBlock1KeysPart11Item1 (case5BoolAndTrue case5SourceBlock1KeysPart11Item2 (case5BoolAndTrue case5SourceBlock1KeysPart11Item3 rfl))))

private theorem case5SourceBlock1RowsPart12Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry94.2) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry99.2))) && (((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry97.2) && (sparseRow (case5LookupBlock case5BlockCache 1) case5BEntry101.2)))) = true := by decide +kernel

theorem case5SourceBlock1RowsPart12Item0 : case5RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).1).1)
theorem case5SourceBlock1KeysPart12Item0 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock1RowsPart12Item1 : case5RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock1KeysPart12Item1 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock1RowsPart12Item2 : case5RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock1KeysPart12Item2 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock1RowsPart12Item3 : case5RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock1KeysPart12Item3 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock1RowsPart12 : case5RowsForBlock1Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part12, List.all_cons, List.all_nil, case5SourceBlock1RowsPart12Item0, case5SourceBlock1RowsPart12Item1, case5SourceBlock1RowsPart12Item2, case5SourceBlock1RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock1KeysPart12 :
    case5RowsForBlock1Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart12Item0 (case5BoolAndTrue case5SourceBlock1KeysPart12Item1 (case5BoolAndTrue case5SourceBlock1KeysPart12Item2 (case5BoolAndTrue case5SourceBlock1KeysPart12Item3 rfl))))

theorem case5SourceBlock1RowsPart13Item0 : case5RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock1KeysPart13Item0 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock1RowsPart13Item1 : case5RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock1KeysPart13Item1 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock1RowsPart13Item2 : case5RowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock1RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock1KeysPart13Item2 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock1RowsPart13 : case5RowsForBlock1Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock1Part13, List.all_cons, List.all_nil, case5SourceBlock1RowsPart13Item0, case5SourceBlock1RowsPart13Item1, case5SourceBlock1RowsPart13Item2, Bool.true_and]

theorem case5SourceBlock1KeysPart13 :
    case5RowsForBlock1Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock1KeysPart13Item0 (case5BoolAndTrue case5SourceBlock1KeysPart13Item1 (case5BoolAndTrue case5SourceBlock1KeysPart13Item2 rfl)))

theorem case5SourceBlock1Rows :
    case5RangeCheck case5ActualBlockRowsOK 1 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock1.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock1RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock1RowsPart0 p hp

theorem case5SourceBlock1Keys :
    case5RangeCheck case5ActualBlockKeysOK 1 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock1KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock1KeysPart0 p hp


theorem case5SourceBlock2Enum :
    case5RangeCheck case5RowBlockCheck 2 1 = true :=
  case5BoundedRows_check 2 (by decide +kernel)

private theorem case5SourceBlock2RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry11.2)))) = true := by decide +kernel

theorem case5SourceBlock2RowsPart0Item0 : case5RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock2KeysPart0Item0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock2RowsPart0Item1 : case5RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock2KeysPart0Item1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock2RowsPart0Item2 : case5RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock2KeysPart0Item2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock2RowsPart0Item3 : case5RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock2KeysPart0Item3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock2RowsPart0 : case5RowsForBlock2Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part0, List.all_cons, List.all_nil, case5SourceBlock2RowsPart0Item0, case5SourceBlock2RowsPart0Item1, case5SourceBlock2RowsPart0Item2, case5SourceBlock2RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart0 :
    case5RowsForBlock2Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart0Item0 (case5BoolAndTrue case5SourceBlock2KeysPart0Item1 (case5BoolAndTrue case5SourceBlock2KeysPart0Item2 (case5BoolAndTrue case5SourceBlock2KeysPart0Item3 rfl))))

theorem case5SourceBlock2RowsPart1Item0 : case5RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock2KeysPart1Item0 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock2RowsPart1Item1 : case5RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock2KeysPart1Item1 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock2RowsPart1Item2 : case5RowOk ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock2KeysPart1Item2 : decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock2RowsPart1Item3 : case5RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock2KeysPart1Item3 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock2RowsPart1 : case5RowsForBlock2Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part1, List.all_cons, List.all_nil, case5SourceBlock2RowsPart1Item0, case5SourceBlock2RowsPart1Item1, case5SourceBlock2RowsPart1Item2, case5SourceBlock2RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart1 :
    case5RowsForBlock2Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart1Item0 (case5BoolAndTrue case5SourceBlock2KeysPart1Item1 (case5BoolAndTrue case5SourceBlock2KeysPart1Item2 (case5BoolAndTrue case5SourceBlock2KeysPart1Item3 rfl))))

private theorem case5SourceBlock2RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry13.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry15.2))) && (((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry27.2)))) = true := by decide +kernel

theorem case5SourceBlock2RowsPart2Item0 : case5RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock2KeysPart2Item0 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock2RowsPart2Item1 : case5RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock2KeysPart2Item1 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock2RowsPart2Item2 : case5RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock2KeysPart2Item2 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock2RowsPart2Item3 : case5RowOk ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock2KeysPart2Item3 : decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock2RowsPart2 : case5RowsForBlock2Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part2, List.all_cons, List.all_nil, case5SourceBlock2RowsPart2Item0, case5SourceBlock2RowsPart2Item1, case5SourceBlock2RowsPart2Item2, case5SourceBlock2RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart2 :
    case5RowsForBlock2Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart2Item0 (case5BoolAndTrue case5SourceBlock2KeysPart2Item1 (case5BoolAndTrue case5SourceBlock2KeysPart2Item2 (case5BoolAndTrue case5SourceBlock2KeysPart2Item3 rfl))))

theorem case5SourceBlock2RowsPart3Item0 : case5RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock2KeysPart3Item0 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock2RowsPart3Item1 : case5RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock2KeysPart3Item1 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock2RowsPart3Item2 : case5RowOk ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock2KeysPart3Item2 : decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock2RowsPart3Item3 : case5RowOk ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock2KeysPart3Item3 : decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock2RowsPart3 : case5RowsForBlock2Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part3, List.all_cons, List.all_nil, case5SourceBlock2RowsPart3Item0, case5SourceBlock2RowsPart3Item1, case5SourceBlock2RowsPart3Item2, case5SourceBlock2RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart3 :
    case5RowsForBlock2Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart3Item0 (case5BoolAndTrue case5SourceBlock2KeysPart3Item1 (case5BoolAndTrue case5SourceBlock2KeysPart3Item2 (case5BoolAndTrue case5SourceBlock2KeysPart3Item3 rfl))))

private theorem case5SourceBlock2RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry67.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry68.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry69.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry74.2))) && (((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry91.2)))) = true := by decide +kernel

theorem case5SourceBlock2RowsPart4Item0 : case5RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock2KeysPart4Item0 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock2RowsPart4Item1 : case5RowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock2KeysPart4Item1 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock2RowsPart4Item2 : case5RowOk ((2,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock2KeysPart4Item2 : decide (((2,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock2RowsPart4Item3 : case5RowOk ((2,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock2KeysPart4Item3 : decide (((2,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock2RowsPart4 : case5RowsForBlock2Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part4, List.all_cons, List.all_nil, case5SourceBlock2RowsPart4Item0, case5SourceBlock2RowsPart4Item1, case5SourceBlock2RowsPart4Item2, case5SourceBlock2RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart4 :
    case5RowsForBlock2Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart4Item0 (case5BoolAndTrue case5SourceBlock2KeysPart4Item1 (case5BoolAndTrue case5SourceBlock2KeysPart4Item2 (case5BoolAndTrue case5SourceBlock2KeysPart4Item3 rfl))))

theorem case5SourceBlock2RowsPart5Item0 : case5RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock2KeysPart5Item0 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock2RowsPart5Item1 : case5RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock2KeysPart5Item1 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock2RowsPart5Item2 : case5RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock2KeysPart5Item2 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock2RowsPart5Item3 : case5RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock2KeysPart5Item3 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock2RowsPart5 : case5RowsForBlock2Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part5, List.all_cons, List.all_nil, case5SourceBlock2RowsPart5Item0, case5SourceBlock2RowsPart5Item1, case5SourceBlock2RowsPart5Item2, case5SourceBlock2RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart5 :
    case5RowsForBlock2Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart5Item0 (case5BoolAndTrue case5SourceBlock2KeysPart5Item1 (case5BoolAndTrue case5SourceBlock2KeysPart5Item2 (case5BoolAndTrue case5SourceBlock2KeysPart5Item3 rfl))))

private theorem case5SourceBlock2RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry93.2))) && (((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry95.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry103.2)))) = true := by decide +kernel

theorem case5SourceBlock2RowsPart6Item0 : case5RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock2KeysPart6Item0 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock2RowsPart6Item1 : case5RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock2KeysPart6Item1 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock2RowsPart6Item2 : case5RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock2KeysPart6Item2 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock2RowsPart6Item3 : case5RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock2KeysPart6Item3 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock2RowsPart6 : case5RowsForBlock2Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part6, List.all_cons, List.all_nil, case5SourceBlock2RowsPart6Item0, case5SourceBlock2RowsPart6Item1, case5SourceBlock2RowsPart6Item2, case5SourceBlock2RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart6 :
    case5RowsForBlock2Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart6Item0 (case5BoolAndTrue case5SourceBlock2KeysPart6Item1 (case5BoolAndTrue case5SourceBlock2KeysPart6Item2 (case5BoolAndTrue case5SourceBlock2KeysPart6Item3 rfl))))

theorem case5SourceBlock2RowsPart7Item0 : case5RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock2KeysPart7Item0 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock2RowsPart7Item1 : case5RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock2KeysPart7Item1 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock2RowsPart7Item2 : case5RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock2KeysPart7Item2 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock2RowsPart7Item3 : case5RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock2KeysPart7Item3 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock2RowsPart7 : case5RowsForBlock2Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part7, List.all_cons, List.all_nil, case5SourceBlock2RowsPart7Item0, case5SourceBlock2RowsPart7Item1, case5SourceBlock2RowsPart7Item2, case5SourceBlock2RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart7 :
    case5RowsForBlock2Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart7Item0 (case5BoolAndTrue case5SourceBlock2KeysPart7Item1 (case5BoolAndTrue case5SourceBlock2KeysPart7Item2 (case5BoolAndTrue case5SourceBlock2KeysPart7Item3 rfl))))

private theorem case5SourceBlock2RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry105.2))) && (((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry97.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry101.2)) && ((sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry106.2) && (sparseRow (case5LookupBlock case5BlockCache 2) case5BEntry107.2)))) = true := by decide +kernel

theorem case5SourceBlock2RowsPart8Item0 : case5RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock2KeysPart8Item0 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock2RowsPart8Item1 : case5RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock2KeysPart8Item1 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock2RowsPart8Item2 : case5RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock2KeysPart8Item2 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock2RowsPart8Item3 : case5RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock2KeysPart8Item3 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock2RowsPart8 : case5RowsForBlock2Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part8, List.all_cons, List.all_nil, case5SourceBlock2RowsPart8Item0, case5SourceBlock2RowsPart8Item1, case5SourceBlock2RowsPart8Item2, case5SourceBlock2RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart8 :
    case5RowsForBlock2Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart8Item0 (case5BoolAndTrue case5SourceBlock2KeysPart8Item1 (case5BoolAndTrue case5SourceBlock2KeysPart8Item2 (case5BoolAndTrue case5SourceBlock2KeysPart8Item3 rfl))))

theorem case5SourceBlock2RowsPart9Item0 : case5RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock2KeysPart9Item0 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock2RowsPart9Item1 : case5RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock2KeysPart9Item1 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock2RowsPart9Item2 : case5RowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock2KeysPart9Item2 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock2RowsPart9Item3 : case5RowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock2RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock2KeysPart9Item3 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock2RowsPart9 : case5RowsForBlock2Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock2Part9, List.all_cons, List.all_nil, case5SourceBlock2RowsPart9Item0, case5SourceBlock2RowsPart9Item1, case5SourceBlock2RowsPart9Item2, case5SourceBlock2RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock2KeysPart9 :
    case5RowsForBlock2Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock2KeysPart9Item0 (case5BoolAndTrue case5SourceBlock2KeysPart9Item1 (case5BoolAndTrue case5SourceBlock2KeysPart9Item2 (case5BoolAndTrue case5SourceBlock2KeysPart9Item3 rfl))))

theorem case5SourceBlock2Rows :
    case5RangeCheck case5ActualBlockRowsOK 2 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock2.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock2RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock2RowsPart0 p hp

theorem case5SourceBlock2Keys :
    case5RangeCheck case5ActualBlockKeysOK 2 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock2KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock2KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
