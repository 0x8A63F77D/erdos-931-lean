module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock1Enum :
    case4RangeCheck case4RowBlockCheck 1 1 = true :=
  case4BoundedRows_check 1 (by decide +kernel)

private theorem case4SourceBlock1RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart0Item0 : case4RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart0Item0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock1RowsPart0Item1 : case4RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart0Item1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock1RowsPart0Item2 : case4RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart0Item2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock1RowsPart0Item3 : case4RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart0Item3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock1RowsPart0 : case4RowsForBlock1Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part0, List.all_cons, List.all_nil, case4SourceBlock1RowsPart0Item0, case4SourceBlock1RowsPart0Item1, case4SourceBlock1RowsPart0Item2, case4SourceBlock1RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart0 :
    case4RowsForBlock1Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart0Item0 (case4BoolAndTrue case4SourceBlock1KeysPart0Item1 (case4BoolAndTrue case4SourceBlock1KeysPart0Item2 (case4BoolAndTrue case4SourceBlock1KeysPart0Item3 rfl))))

theorem case4SourceBlock1RowsPart1Item0 : case4RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart1Item0 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock1RowsPart1Item1 : case4RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart1Item1 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock1RowsPart1Item2 : case4RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart1Item2 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock1RowsPart1Item3 : case4RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart1Item3 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock1RowsPart1 : case4RowsForBlock1Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part1, List.all_cons, List.all_nil, case4SourceBlock1RowsPart1Item0, case4SourceBlock1RowsPart1Item1, case4SourceBlock1RowsPart1Item2, case4SourceBlock1RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart1 :
    case4RowsForBlock1Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart1Item0 (case4BoolAndTrue case4SourceBlock1KeysPart1Item1 (case4BoolAndTrue case4SourceBlock1KeysPart1Item2 (case4BoolAndTrue case4SourceBlock1KeysPart1Item3 rfl))))

private theorem case4SourceBlock1RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry8.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry13.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry15.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry16.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry17.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart2Item0 : case4RowOk ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart2Item0 : decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8 (by decide))

theorem case4SourceBlock1RowsPart2Item1 : case4RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart2Item1 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock1RowsPart2Item2 : case4RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart2Item2 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock1RowsPart2Item3 : case4RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart2Item3 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock1RowsPart2 : case4RowsForBlock1Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part2, List.all_cons, List.all_nil, case4SourceBlock1RowsPart2Item0, case4SourceBlock1RowsPart2Item1, case4SourceBlock1RowsPart2Item2, case4SourceBlock1RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart2 :
    case4RowsForBlock1Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart2Item0 (case4BoolAndTrue case4SourceBlock1KeysPart2Item1 (case4BoolAndTrue case4SourceBlock1KeysPart2Item2 (case4BoolAndTrue case4SourceBlock1KeysPart2Item3 rfl))))

theorem case4SourceBlock1RowsPart3Item0 : case4RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart3Item0 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock1RowsPart3Item1 : case4RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart3Item1 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock1RowsPart3Item2 : case4RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart3Item2 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock1RowsPart3Item3 : case4RowOk ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart3Item3 : decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17 (by decide))

theorem case4SourceBlock1RowsPart3 : case4RowsForBlock1Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part3, List.all_cons, List.all_nil, case4SourceBlock1RowsPart3Item0, case4SourceBlock1RowsPart3Item1, case4SourceBlock1RowsPart3Item2, case4SourceBlock1RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart3 :
    case4RowsForBlock1Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart3Item0 (case4BoolAndTrue case4SourceBlock1KeysPart3Item1 (case4BoolAndTrue case4SourceBlock1KeysPart3Item2 (case4BoolAndTrue case4SourceBlock1KeysPart3Item3 rfl))))

private theorem case4SourceBlock1RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry23.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry24.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry27.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry28.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry29.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart4Item0 : case4RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart4Item0 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock1RowsPart4Item1 : case4RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart4Item1 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock1RowsPart4Item2 : case4RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart4Item2 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock1RowsPart4Item3 : case4RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart4Item3 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock1RowsPart4 : case4RowsForBlock1Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part4, List.all_cons, List.all_nil, case4SourceBlock1RowsPart4Item0, case4SourceBlock1RowsPart4Item1, case4SourceBlock1RowsPart4Item2, case4SourceBlock1RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart4 :
    case4RowsForBlock1Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart4Item0 (case4BoolAndTrue case4SourceBlock1KeysPart4Item1 (case4BoolAndTrue case4SourceBlock1KeysPart4Item2 (case4BoolAndTrue case4SourceBlock1KeysPart4Item3 rfl))))

theorem case4SourceBlock1RowsPart5Item0 : case4RowOk ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart5Item0 : decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24 (by decide))

theorem case4SourceBlock1RowsPart5Item1 : case4RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart5Item1 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock1RowsPart5Item2 : case4RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart5Item2 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock1RowsPart5Item3 : case4RowOk ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart5Item3 : decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29 (by decide))

theorem case4SourceBlock1RowsPart5 : case4RowsForBlock1Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part5, List.all_cons, List.all_nil, case4SourceBlock1RowsPart5Item0, case4SourceBlock1RowsPart5Item1, case4SourceBlock1RowsPart5Item2, case4SourceBlock1RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart5 :
    case4RowsForBlock1Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart5Item0 (case4BoolAndTrue case4SourceBlock1KeysPart5Item1 (case4BoolAndTrue case4SourceBlock1KeysPart5Item2 (case4BoolAndTrue case4SourceBlock1KeysPart5Item3 rfl))))

private theorem case4SourceBlock1RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry32.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry36.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry37.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry49.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry50.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry51.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry52.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry55.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart6Item0 : case4RowOk ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart6Item0 : decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32 (by decide))

theorem case4SourceBlock1RowsPart6Item1 : case4RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart6Item1 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock1RowsPart6Item2 : case4RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart6Item2 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock1RowsPart6Item3 : case4RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart6Item3 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock1RowsPart6 : case4RowsForBlock1Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part6, List.all_cons, List.all_nil, case4SourceBlock1RowsPart6Item0, case4SourceBlock1RowsPart6Item1, case4SourceBlock1RowsPart6Item2, case4SourceBlock1RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart6 :
    case4RowsForBlock1Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart6Item0 (case4BoolAndTrue case4SourceBlock1KeysPart6Item1 (case4BoolAndTrue case4SourceBlock1KeysPart6Item2 (case4BoolAndTrue case4SourceBlock1KeysPart6Item3 rfl))))

theorem case4SourceBlock1RowsPart7Item0 : case4RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart7Item0 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock1RowsPart7Item1 : case4RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart7Item1 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51 (by decide))

theorem case4SourceBlock1RowsPart7Item2 : case4RowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart7Item2 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52 (by decide))

theorem case4SourceBlock1RowsPart7Item3 : case4RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart7Item3 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55 (by decide))

theorem case4SourceBlock1RowsPart7 : case4RowsForBlock1Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part7, List.all_cons, List.all_nil, case4SourceBlock1RowsPart7Item0, case4SourceBlock1RowsPart7Item1, case4SourceBlock1RowsPart7Item2, case4SourceBlock1RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart7 :
    case4RowsForBlock1Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart7Item0 (case4BoolAndTrue case4SourceBlock1KeysPart7Item1 (case4BoolAndTrue case4SourceBlock1KeysPart7Item2 (case4BoolAndTrue case4SourceBlock1KeysPart7Item3 rfl))))

private theorem case4SourceBlock1RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry56.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry68.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart8Item0 : case4RowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart8Item0 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56 (by decide))

theorem case4SourceBlock1RowsPart8Item1 : case4RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart8Item1 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock1RowsPart8Item2 : case4RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart8Item2 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock1RowsPart8Item3 : case4RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart8Item3 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock1RowsPart8 : case4RowsForBlock1Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part8, List.all_cons, List.all_nil, case4SourceBlock1RowsPart8Item0, case4SourceBlock1RowsPart8Item1, case4SourceBlock1RowsPart8Item2, case4SourceBlock1RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart8 :
    case4RowsForBlock1Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart8Item0 (case4BoolAndTrue case4SourceBlock1KeysPart8Item1 (case4BoolAndTrue case4SourceBlock1KeysPart8Item2 (case4BoolAndTrue case4SourceBlock1KeysPart8Item3 rfl))))

theorem case4SourceBlock1RowsPart9Item0 : case4RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart9Item0 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock1RowsPart9Item1 : case4RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart9Item1 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock1RowsPart9Item2 : case4RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart9Item2 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock1RowsPart9Item3 : case4RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart9Item3 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock1RowsPart9 : case4RowsForBlock1Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part9, List.all_cons, List.all_nil, case4SourceBlock1RowsPart9Item0, case4SourceBlock1RowsPart9Item1, case4SourceBlock1RowsPart9Item2, case4SourceBlock1RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart9 :
    case4RowsForBlock1Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart9Item0 (case4BoolAndTrue case4SourceBlock1KeysPart9Item1 (case4BoolAndTrue case4SourceBlock1KeysPart9Item2 (case4BoolAndTrue case4SourceBlock1KeysPart9Item3 rfl))))

private theorem case4SourceBlock1RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry80.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry71.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry73.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry74.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart10Item0 : case4RowOk ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart10Item0 : decide (((1,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock1RowsPart10Item1 : case4RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart10Item1 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock1RowsPart10Item2 : case4RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart10Item2 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock1RowsPart10Item3 : case4RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart10Item3 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock1RowsPart10 : case4RowsForBlock1Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part10, List.all_cons, List.all_nil, case4SourceBlock1RowsPart10Item0, case4SourceBlock1RowsPart10Item1, case4SourceBlock1RowsPart10Item2, case4SourceBlock1RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart10 :
    case4RowsForBlock1Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart10Item0 (case4BoolAndTrue case4SourceBlock1KeysPart10Item1 (case4BoolAndTrue case4SourceBlock1KeysPart10Item2 (case4BoolAndTrue case4SourceBlock1KeysPart10Item3 rfl))))

theorem case4SourceBlock1RowsPart11Item0 : case4RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart11Item0 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock1RowsPart11Item1 : case4RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart11Item1 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock1RowsPart11Item2 : case4RowOk ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart11Item2 : decide (((1,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock1RowsPart11Item3 : case4RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart11Item3 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock1RowsPart11 : case4RowsForBlock1Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part11, List.all_cons, List.all_nil, case4SourceBlock1RowsPart11Item0, case4SourceBlock1RowsPart11Item1, case4SourceBlock1RowsPart11Item2, case4SourceBlock1RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart11 :
    case4RowsForBlock1Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart11Item0 (case4BoolAndTrue case4SourceBlock1KeysPart11Item1 (case4BoolAndTrue case4SourceBlock1KeysPart11Item2 (case4BoolAndTrue case4SourceBlock1KeysPart11Item3 rfl))))

private theorem case4SourceBlock1RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry76.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry82.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry77.2))) && (((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry78.2)) && ((sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry79.2) && (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry84.2)))) = true := by decide +kernel

theorem case4SourceBlock1RowsPart12Item0 : case4RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock1KeysPart12Item0 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock1RowsPart12Item1 : case4RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock1KeysPart12Item1 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock1RowsPart12Item2 : case4RowOk ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock1KeysPart12Item2 : decide (((1,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock1RowsPart12Item3 : case4RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock1KeysPart12Item3 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock1RowsPart12 : case4RowsForBlock1Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part12, List.all_cons, List.all_nil, case4SourceBlock1RowsPart12Item0, case4SourceBlock1RowsPart12Item1, case4SourceBlock1RowsPart12Item2, case4SourceBlock1RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart12 :
    case4RowsForBlock1Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart12Item0 (case4BoolAndTrue case4SourceBlock1KeysPart12Item1 (case4BoolAndTrue case4SourceBlock1KeysPart12Item2 (case4BoolAndTrue case4SourceBlock1KeysPart12Item3 rfl))))

theorem case4SourceBlock1RowsPart13Item0 : case4RowOk ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock1KeysPart13Item0 : decide (((1,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock1RowsPart13Item1 : case4RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock1KeysPart13Item1 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock1RowsPart13Item2 : case4RowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock1KeysPart13Item2 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock1RowsPart13Item3 : case4RowOk ((1,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock1RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock1KeysPart13Item3 : decide (((1,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock1RowsPart13 : case4RowsForBlock1Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part13, List.all_cons, List.all_nil, case4SourceBlock1RowsPart13Item0, case4SourceBlock1RowsPart13Item1, case4SourceBlock1RowsPart13Item2, case4SourceBlock1RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock1KeysPart13 :
    case4RowsForBlock1Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((1,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart13Item0 (case4BoolAndTrue case4SourceBlock1KeysPart13Item1 (case4BoolAndTrue case4SourceBlock1KeysPart13Item2 (case4BoolAndTrue case4SourceBlock1KeysPart13Item3 rfl))))

private theorem case4SourceBlock1RowsPart14Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 1) case4BEntry85.2) = true := by decide +kernel

theorem case4SourceBlock1RowsPart14Item0 : case4RowOk ((1,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((1,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero case4SourceBlock1RowsPart14Item0_batch)
theorem case4SourceBlock1KeysPart14Item0 : decide (((1,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((1,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock1RowsPart14 : case4RowsForBlock1Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock1Part14, List.all_cons, List.all_nil, case4SourceBlock1RowsPart14Item0, Bool.true_and]

theorem case4SourceBlock1KeysPart14 :
    case4RowsForBlock1Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((1,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock1KeysPart14Item0 rfl)

theorem case4SourceBlock1Rows :
    case4RangeCheck case4ActualBlockRowsOK 1 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock1.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock1RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock1RowsPart0 p hp

theorem case4SourceBlock1Keys :
    case4RangeCheck case4ActualBlockKeysOK 1 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock1 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock1KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock1KeysPart0 p hp


theorem case4SourceBlock2Enum :
    case4RangeCheck case4RowBlockCheck 2 1 = true :=
  case4BoundedRows_check 2 (by decide +kernel)

private theorem case4SourceBlock2RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry11.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart0Item0 : case4RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart0Item0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock2RowsPart0Item1 : case4RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart0Item1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock2RowsPart0Item2 : case4RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart0Item2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock2RowsPart0Item3 : case4RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart0Item3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock2RowsPart0 : case4RowsForBlock2Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part0, List.all_cons, List.all_nil, case4SourceBlock2RowsPart0Item0, case4SourceBlock2RowsPart0Item1, case4SourceBlock2RowsPart0Item2, case4SourceBlock2RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart0 :
    case4RowsForBlock2Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart0Item0 (case4BoolAndTrue case4SourceBlock2KeysPart0Item1 (case4BoolAndTrue case4SourceBlock2KeysPart0Item2 (case4BoolAndTrue case4SourceBlock2KeysPart0Item3 rfl))))

theorem case4SourceBlock2RowsPart1Item0 : case4RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart1Item0 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock2RowsPart1Item1 : case4RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart1Item1 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock2RowsPart1Item2 : case4RowOk ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart1Item2 : decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock2RowsPart1Item3 : case4RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart1Item3 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock2RowsPart1 : case4RowsForBlock2Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part1, List.all_cons, List.all_nil, case4SourceBlock2RowsPart1Item0, case4SourceBlock2RowsPart1Item1, case4SourceBlock2RowsPart1Item2, case4SourceBlock2RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart1 :
    case4RowsForBlock2Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart1Item0 (case4BoolAndTrue case4SourceBlock2KeysPart1Item1 (case4BoolAndTrue case4SourceBlock2KeysPart1Item2 (case4BoolAndTrue case4SourceBlock2KeysPart1Item3 rfl))))

private theorem case4SourceBlock2RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry13.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry15.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry27.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart2Item0 : case4RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart2Item0 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock2RowsPart2Item1 : case4RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart2Item1 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock2RowsPart2Item2 : case4RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart2Item2 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock2RowsPart2Item3 : case4RowOk ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart2Item3 : decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock2RowsPart2 : case4RowsForBlock2Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part2, List.all_cons, List.all_nil, case4SourceBlock2RowsPart2Item0, case4SourceBlock2RowsPart2Item1, case4SourceBlock2RowsPart2Item2, case4SourceBlock2RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart2 :
    case4RowsForBlock2Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart2Item0 (case4BoolAndTrue case4SourceBlock2KeysPart2Item1 (case4BoolAndTrue case4SourceBlock2KeysPart2Item2 (case4BoolAndTrue case4SourceBlock2KeysPart2Item3 rfl))))

theorem case4SourceBlock2RowsPart3Item0 : case4RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart3Item0 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock2RowsPart3Item1 : case4RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart3Item1 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock2RowsPart3Item2 : case4RowOk ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart3Item2 : decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock2RowsPart3Item3 : case4RowOk ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart3Item3 : decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock2RowsPart3 : case4RowsForBlock2Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part3, List.all_cons, List.all_nil, case4SourceBlock2RowsPart3Item0, case4SourceBlock2RowsPart3Item1, case4SourceBlock2RowsPart3Item2, case4SourceBlock2RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart3 :
    case4RowsForBlock2Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart3Item0 (case4BoolAndTrue case4SourceBlock2KeysPart3Item1 (case4BoolAndTrue case4SourceBlock2KeysPart3Item2 (case4BoolAndTrue case4SourceBlock2KeysPart3Item3 rfl))))

private theorem case4SourceBlock2RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry49.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry50.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry63.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry67.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart4Item0 : case4RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart4Item0 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock2RowsPart4Item1 : case4RowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart4Item1 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock2RowsPart4Item2 : case4RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart4Item2 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock2RowsPart4Item3 : case4RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart4Item3 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock2RowsPart4 : case4RowsForBlock2Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part4, List.all_cons, List.all_nil, case4SourceBlock2RowsPart4Item0, case4SourceBlock2RowsPart4Item1, case4SourceBlock2RowsPart4Item2, case4SourceBlock2RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart4 :
    case4RowsForBlock2Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart4Item0 (case4BoolAndTrue case4SourceBlock2KeysPart4Item1 (case4BoolAndTrue case4SourceBlock2KeysPart4Item2 (case4BoolAndTrue case4SourceBlock2KeysPart4Item3 rfl))))

theorem case4SourceBlock2RowsPart5Item0 : case4RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart5Item0 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock2RowsPart5Item1 : case4RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart5Item1 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock2RowsPart5Item2 : case4RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart5Item2 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock2RowsPart5Item3 : case4RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart5Item3 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock2RowsPart5 : case4RowsForBlock2Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part5, List.all_cons, List.all_nil, case4SourceBlock2RowsPart5Item0, case4SourceBlock2RowsPart5Item1, case4SourceBlock2RowsPart5Item2, case4SourceBlock2RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart5 :
    case4RowsForBlock2Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart5Item0 (case4BoolAndTrue case4SourceBlock2KeysPart5Item1 (case4BoolAndTrue case4SourceBlock2KeysPart5Item2 (case4BoolAndTrue case4SourceBlock2KeysPart5Item3 rfl))))

private theorem case4SourceBlock2RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry80.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry86.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry69.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry73.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart6Item0 : case4RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart6Item0 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock2RowsPart6Item1 : case4RowOk ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart6Item1 : decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock2RowsPart6Item2 : case4RowOk ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart6Item2 : decide (((2,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry86 case4BEntryMem86 (by decide))

theorem case4SourceBlock2RowsPart6Item3 : case4RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart6Item3 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock2RowsPart6 : case4RowsForBlock2Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part6, List.all_cons, List.all_nil, case4SourceBlock2RowsPart6Item0, case4SourceBlock2RowsPart6Item1, case4SourceBlock2RowsPart6Item2, case4SourceBlock2RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart6 :
    case4RowsForBlock2Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart6Item0 (case4BoolAndTrue case4SourceBlock2KeysPart6Item1 (case4BoolAndTrue case4SourceBlock2KeysPart6Item2 (case4BoolAndTrue case4SourceBlock2KeysPart6Item3 rfl))))

theorem case4SourceBlock2RowsPart7Item0 : case4RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart7Item0 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock2RowsPart7Item1 : case4RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart7Item1 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock2RowsPart7Item2 : case4RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart7Item2 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock2RowsPart7Item3 : case4RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart7Item3 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock2RowsPart7 : case4RowsForBlock2Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part7, List.all_cons, List.all_nil, case4SourceBlock2RowsPart7Item0, case4SourceBlock2RowsPart7Item1, case4SourceBlock2RowsPart7Item2, case4SourceBlock2RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart7 :
    case4RowsForBlock2Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart7Item0 (case4BoolAndTrue case4SourceBlock2KeysPart7Item1 (case4BoolAndTrue case4SourceBlock2KeysPart7Item2 (case4BoolAndTrue case4SourceBlock2KeysPart7Item3 rfl))))

private theorem case4SourceBlock2RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry81.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry87.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry75.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry88.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry77.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart8Item0 : case4RowOk ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart8Item0 : decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock2RowsPart8Item1 : case4RowOk ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart8Item1 : decide (((2,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry87 case4BEntryMem87 (by decide))

theorem case4SourceBlock2RowsPart8Item2 : case4RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart8Item2 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock2RowsPart8Item3 : case4RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart8Item3 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock2RowsPart8 : case4RowsForBlock2Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part8, List.all_cons, List.all_nil, case4SourceBlock2RowsPart8Item0, case4SourceBlock2RowsPart8Item1, case4SourceBlock2RowsPart8Item2, case4SourceBlock2RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart8 :
    case4RowsForBlock2Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart8Item0 (case4BoolAndTrue case4SourceBlock2KeysPart8Item1 (case4BoolAndTrue case4SourceBlock2KeysPart8Item2 (case4BoolAndTrue case4SourceBlock2KeysPart8Item3 rfl))))

theorem case4SourceBlock2RowsPart9Item0 : case4RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart9Item0 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock2RowsPart9Item1 : case4RowOk ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart9Item1 : decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock2RowsPart9Item2 : case4RowOk ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart9Item2 : decide (((2,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry88 case4BEntryMem88 (by decide))

theorem case4SourceBlock2RowsPart9Item3 : case4RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart9Item3 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock2RowsPart9 : case4RowsForBlock2Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part9, List.all_cons, List.all_nil, case4SourceBlock2RowsPart9Item0, case4SourceBlock2RowsPart9Item1, case4SourceBlock2RowsPart9Item2, case4SourceBlock2RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart9 :
    case4RowsForBlock2Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart9Item0 (case4BoolAndTrue case4SourceBlock2KeysPart9Item1 (case4BoolAndTrue case4SourceBlock2KeysPart9Item2 (case4BoolAndTrue case4SourceBlock2KeysPart9Item3 rfl))))

private theorem case4SourceBlock2RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry83.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry89.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry90.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry91.2))) && (((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry92.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry78.2)) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry79.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry84.2)))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart10Item0 : case4RowOk ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock2KeysPart10Item0 : decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock2RowsPart10Item1 : case4RowOk ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock2KeysPart10Item1 : decide (((2,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry89 case4BEntryMem89 (by decide))

theorem case4SourceBlock2RowsPart10Item2 : case4RowOk ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock2KeysPart10Item2 : decide (((2,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry90 case4BEntryMem90 (by decide))

theorem case4SourceBlock2RowsPart10Item3 : case4RowOk ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock2KeysPart10Item3 : decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock2RowsPart10 : case4RowsForBlock2Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part10, List.all_cons, List.all_nil, case4SourceBlock2RowsPart10Item0, case4SourceBlock2RowsPart10Item1, case4SourceBlock2RowsPart10Item2, case4SourceBlock2RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart10 :
    case4RowsForBlock2Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart10Item0 (case4BoolAndTrue case4SourceBlock2KeysPart10Item1 (case4BoolAndTrue case4SourceBlock2KeysPart10Item2 (case4BoolAndTrue case4SourceBlock2KeysPart10Item3 rfl))))

theorem case4SourceBlock2RowsPart11Item0 : case4RowOk ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock2KeysPart11Item0 : decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock2RowsPart11Item1 : case4RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock2KeysPart11Item1 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock2RowsPart11Item2 : case4RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock2KeysPart11Item2 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry79 case4BEntryMem79 (by decide))

theorem case4SourceBlock2RowsPart11Item3 : case4RowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock2KeysPart11Item3 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry84 case4BEntryMem84 (by decide))

theorem case4SourceBlock2RowsPart11 : case4RowsForBlock2Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part11, List.all_cons, List.all_nil, case4SourceBlock2RowsPart11Item0, case4SourceBlock2RowsPart11Item1, case4SourceBlock2RowsPart11Item2, case4SourceBlock2RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock2KeysPart11 :
    case4RowsForBlock2Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart11Item0 (case4BoolAndTrue case4SourceBlock2KeysPart11Item1 (case4BoolAndTrue case4SourceBlock2KeysPart11Item2 (case4BoolAndTrue case4SourceBlock2KeysPart11Item3 rfl))))

private theorem case4SourceBlock2RowsPart12Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry93.2) && ((sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry85.2) && (sparseRow (case4LookupBlock case4BlockCache 2) case4BEntry94.2))) = true := by decide +kernel

theorem case4SourceBlock2RowsPart12Item0 : case4RowOk ((2,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock2RowsPart12Item0_batch).1)
theorem case4SourceBlock2KeysPart12Item0 : decide (((2,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry93 case4BEntryMem93 (by decide))

theorem case4SourceBlock2RowsPart12Item1 : case4RowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart12Item0_batch).2).1)
theorem case4SourceBlock2KeysPart12Item1 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry85 case4BEntryMem85 (by decide))

theorem case4SourceBlock2RowsPart12Item2 : case4RowOk ((2,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((2,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock2RowsPart12Item0_batch).2).2)
theorem case4SourceBlock2KeysPart12Item2 : decide (((2,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((2,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry94 case4BEntryMem94 (by decide))

theorem case4SourceBlock2RowsPart12 : case4RowsForBlock2Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock2Part12, List.all_cons, List.all_nil, case4SourceBlock2RowsPart12Item0, case4SourceBlock2RowsPart12Item1, case4SourceBlock2RowsPart12Item2, Bool.true_and]

theorem case4SourceBlock2KeysPart12 :
    case4RowsForBlock2Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((2,⟨1,1,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((2,⟨1,1,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock2KeysPart12Item0 (case4BoolAndTrue case4SourceBlock2KeysPart12Item1 (case4BoolAndTrue case4SourceBlock2KeysPart12Item2 rfl)))

theorem case4SourceBlock2Rows :
    case4RangeCheck case4ActualBlockRowsOK 2 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock2.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock2RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock2RowsPart0 p hp

theorem case4SourceBlock2Keys :
    case4RangeCheck case4ActualBlockKeysOK 2 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock2 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock2KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock2KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
