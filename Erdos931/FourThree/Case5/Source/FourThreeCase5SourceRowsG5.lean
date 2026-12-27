module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock7Enum :
    case5RangeCheck case5RowBlockCheck 7 1 = true :=
  case5BoundedRows_check 7 (by decide +kernel)

private theorem case5SourceBlock7RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart0Item0 : case5RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart0Item0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock7RowsPart0Item1 : case5RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart0Item1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock7RowsPart0Item2 : case5RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart0Item2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock7RowsPart0Item3 : case5RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart0Item3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock7RowsPart0 : case5RowsForBlock7Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part0, List.all_cons, List.all_nil, case5SourceBlock7RowsPart0Item0, case5SourceBlock7RowsPart0Item1, case5SourceBlock7RowsPart0Item2, case5SourceBlock7RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart0 :
    case5RowsForBlock7Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart0Item0 (case5BoolAndTrue case5SourceBlock7KeysPart0Item1 (case5BoolAndTrue case5SourceBlock7KeysPart0Item2 (case5BoolAndTrue case5SourceBlock7KeysPart0Item3 rfl))))

theorem case5SourceBlock7RowsPart1Item0 : case5RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart1Item0 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock7RowsPart1Item1 : case5RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart1Item1 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock7RowsPart1Item2 : case5RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart1Item2 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock7RowsPart1Item3 : case5RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart1Item3 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock7RowsPart1 : case5RowsForBlock7Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part1, List.all_cons, List.all_nil, case5SourceBlock7RowsPart1Item0, case5SourceBlock7RowsPart1Item1, case5SourceBlock7RowsPart1Item2, case5SourceBlock7RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart1 :
    case5RowsForBlock7Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart1Item0 (case5BoolAndTrue case5SourceBlock7KeysPart1Item1 (case5BoolAndTrue case5SourceBlock7KeysPart1Item2 (case5BoolAndTrue case5SourceBlock7KeysPart1Item3 rfl))))

private theorem case5SourceBlock7RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry8.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry9.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry12.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry14.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry15.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry16.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart2Item0 : case5RowOk ((7,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart2Item0 : decide (((7,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry8 case5BEntryMem8 (by decide))

theorem case5SourceBlock7RowsPart2Item1 : case5RowOk ((7,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry9 case5BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart2Item1 : decide (((7,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry9 case5BEntryMem9 (by decide))

theorem case5SourceBlock7RowsPart2Item2 : case5RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart2Item2 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock7RowsPart2Item3 : case5RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart2Item3 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock7RowsPart2 : case5RowsForBlock7Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part2, List.all_cons, List.all_nil, case5SourceBlock7RowsPart2Item0, case5SourceBlock7RowsPart2Item1, case5SourceBlock7RowsPart2Item2, case5SourceBlock7RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart2 :
    case5RowsForBlock7Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart2Item0 (case5BoolAndTrue case5SourceBlock7KeysPart2Item1 (case5BoolAndTrue case5SourceBlock7KeysPart2Item2 (case5BoolAndTrue case5SourceBlock7KeysPart2Item3 rfl))))

theorem case5SourceBlock7RowsPart3Item0 : case5RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart3Item0 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock7RowsPart3Item1 : case5RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart3Item1 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock7RowsPart3Item2 : case5RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart3Item2 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock7RowsPart3Item3 : case5RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart3Item3 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock7RowsPart3 : case5RowsForBlock7Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part3, List.all_cons, List.all_nil, case5SourceBlock7RowsPart3Item0, case5SourceBlock7RowsPart3Item1, case5SourceBlock7RowsPart3Item2, case5SourceBlock7RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart3 :
    case5RowsForBlock7Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart3Item0 (case5BoolAndTrue case5SourceBlock7KeysPart3Item1 (case5BoolAndTrue case5SourceBlock7KeysPart3Item2 (case5BoolAndTrue case5SourceBlock7KeysPart3Item3 rfl))))

private theorem case5SourceBlock7RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry17.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry18.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry21.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry23.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry24.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry25.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart4Item0 : case5RowOk ((7,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart4Item0 : decide (((7,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry17 case5BEntryMem17 (by decide))

theorem case5SourceBlock7RowsPart4Item1 : case5RowOk ((7,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry18 case5BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart4Item1 : decide (((7,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry18 case5BEntryMem18 (by decide))

theorem case5SourceBlock7RowsPart4Item2 : case5RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart4Item2 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock7RowsPart4Item3 : case5RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart4Item3 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock7RowsPart4 : case5RowsForBlock7Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part4, List.all_cons, List.all_nil, case5SourceBlock7RowsPart4Item0, case5SourceBlock7RowsPart4Item1, case5SourceBlock7RowsPart4Item2, case5SourceBlock7RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart4 :
    case5RowsForBlock7Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart4Item0 (case5BoolAndTrue case5SourceBlock7KeysPart4Item1 (case5BoolAndTrue case5SourceBlock7KeysPart4Item2 (case5BoolAndTrue case5SourceBlock7KeysPart4Item3 rfl))))

theorem case5SourceBlock7RowsPart5Item0 : case5RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart5Item0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock7RowsPart5Item1 : case5RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart5Item1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock7RowsPart5Item2 : case5RowOk ((7,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart5Item2 : decide (((7,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry24 case5BEntryMem24 (by decide))

theorem case5SourceBlock7RowsPart5Item3 : case5RowOk ((7,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry25 case5BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart5Item3 : decide (((7,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry25 case5BEntryMem25 (by decide))

theorem case5SourceBlock7RowsPart5 : case5RowsForBlock7Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part5, List.all_cons, List.all_nil, case5SourceBlock7RowsPart5Item0, case5SourceBlock7RowsPart5Item1, case5SourceBlock7RowsPart5Item2, case5SourceBlock7RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart5 :
    case5RowsForBlock7Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart5Item0 (case5BoolAndTrue case5SourceBlock7KeysPart5Item1 (case5BoolAndTrue case5SourceBlock7KeysPart5Item2 (case5BoolAndTrue case5SourceBlock7KeysPart5Item3 rfl))))

private theorem case5SourceBlock7RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry27.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry28.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry29.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry30.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry32.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry33.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry37.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart6Item0 : case5RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart6Item0 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock7RowsPart6Item1 : case5RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart6Item1 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock7RowsPart6Item2 : case5RowOk ((7,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart6Item2 : decide (((7,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry29 case5BEntryMem29 (by decide))

theorem case5SourceBlock7RowsPart6Item3 : case5RowOk ((7,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry30 case5BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart6Item3 : decide (((7,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry30 case5BEntryMem30 (by decide))

theorem case5SourceBlock7RowsPart6 : case5RowsForBlock7Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part6, List.all_cons, List.all_nil, case5SourceBlock7RowsPart6Item0, case5SourceBlock7RowsPart6Item1, case5SourceBlock7RowsPart6Item2, case5SourceBlock7RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart6 :
    case5RowsForBlock7Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart6Item0 (case5BoolAndTrue case5SourceBlock7KeysPart6Item1 (case5BoolAndTrue case5SourceBlock7KeysPart6Item2 (case5BoolAndTrue case5SourceBlock7KeysPart6Item3 rfl))))

theorem case5SourceBlock7RowsPart7Item0 : case5RowOk ((7,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart7Item0 : decide (((7,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry32 case5BEntryMem32 (by decide))

theorem case5SourceBlock7RowsPart7Item1 : case5RowOk ((7,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry33 case5BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart7Item1 : decide (((7,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry33 case5BEntryMem33 (by decide))

theorem case5SourceBlock7RowsPart7Item2 : case5RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart7Item2 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock7RowsPart7Item3 : case5RowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart7Item3 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock7RowsPart7 : case5RowsForBlock7Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part7, List.all_cons, List.all_nil, case5SourceBlock7RowsPart7Item0, case5SourceBlock7RowsPart7Item1, case5SourceBlock7RowsPart7Item2, case5SourceBlock7RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart7 :
    case5RowsForBlock7Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart7Item0 (case5BoolAndTrue case5SourceBlock7KeysPart7Item1 (case5BoolAndTrue case5SourceBlock7KeysPart7Item2 (case5BoolAndTrue case5SourceBlock7KeysPart7Item3 rfl))))

private theorem case5SourceBlock7RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry39.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry40.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry41.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry42.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry44.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry45.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry46.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart8Item0 : case5RowOk ((7,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart8Item0 : decide (((7,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock7RowsPart8Item1 : case5RowOk ((7,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart8Item1 : decide (((7,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock7RowsPart8Item2 : case5RowOk ((7,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart8Item2 : decide (((7,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40 (by decide))

theorem case5SourceBlock7RowsPart8Item3 : case5RowOk ((7,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart8Item3 : decide (((7,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry41 case5BEntryMem41 (by decide))

theorem case5SourceBlock7RowsPart8 : case5RowsForBlock7Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part8, List.all_cons, List.all_nil, case5SourceBlock7RowsPart8Item0, case5SourceBlock7RowsPart8Item1, case5SourceBlock7RowsPart8Item2, case5SourceBlock7RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart8 :
    case5RowsForBlock7Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart8Item0 (case5BoolAndTrue case5SourceBlock7KeysPart8Item1 (case5BoolAndTrue case5SourceBlock7KeysPart8Item2 (case5BoolAndTrue case5SourceBlock7KeysPart8Item3 rfl))))

theorem case5SourceBlock7RowsPart9Item0 : case5RowOk ((7,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry42 case5BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart9Item0 : decide (((7,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry42 case5BEntryMem42 (by decide))

theorem case5SourceBlock7RowsPart9Item1 : case5RowOk ((7,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart9Item1 : decide (((7,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock7RowsPart9Item2 : case5RowOk ((7,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart9Item2 : decide (((7,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock7RowsPart9Item3 : case5RowOk ((7,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart9Item3 : decide (((7,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46 (by decide))

theorem case5SourceBlock7RowsPart9 : case5RowsForBlock7Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part9, List.all_cons, List.all_nil, case5SourceBlock7RowsPart9Item0, case5SourceBlock7RowsPart9Item1, case5SourceBlock7RowsPart9Item2, case5SourceBlock7RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart9 :
    case5RowsForBlock7Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart9Item0 (case5BoolAndTrue case5SourceBlock7KeysPart9Item1 (case5BoolAndTrue case5SourceBlock7KeysPart9Item2 (case5BoolAndTrue case5SourceBlock7KeysPart9Item3 rfl))))

private theorem case5SourceBlock7RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry47.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry48.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry50.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry51.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry52.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry54.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry56.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry57.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart10Item0 : case5RowOk ((7,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart10Item0 : decide (((7,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry47 case5BEntryMem47 (by decide))

theorem case5SourceBlock7RowsPart10Item1 : case5RowOk ((7,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry48 case5BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart10Item1 : decide (((7,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry48 case5BEntryMem48 (by decide))

theorem case5SourceBlock7RowsPart10Item2 : case5RowOk ((7,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart10Item2 : decide (((7,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50 (by decide))

theorem case5SourceBlock7RowsPart10Item3 : case5RowOk ((7,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart10Item3 : decide (((7,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry51 case5BEntryMem51 (by decide))

theorem case5SourceBlock7RowsPart10 : case5RowsForBlock7Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part10, List.all_cons, List.all_nil, case5SourceBlock7RowsPart10Item0, case5SourceBlock7RowsPart10Item1, case5SourceBlock7RowsPart10Item2, case5SourceBlock7RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart10 :
    case5RowsForBlock7Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart10Item0 (case5BoolAndTrue case5SourceBlock7KeysPart10Item1 (case5BoolAndTrue case5SourceBlock7KeysPart10Item2 (case5BoolAndTrue case5SourceBlock7KeysPart10Item3 rfl))))

theorem case5SourceBlock7RowsPart11Item0 : case5RowOk ((7,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry52 case5BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart11Item0 : decide (((7,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry52 case5BEntryMem52 (by decide))

theorem case5SourceBlock7RowsPart11Item1 : case5RowOk ((7,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry54 case5BEntryMem54
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart11Item1 : decide (((7,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry54 case5BEntryMem54 (by decide))

theorem case5SourceBlock7RowsPart11Item2 : case5RowOk ((7,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart11Item2 : decide (((7,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56 (by decide))

theorem case5SourceBlock7RowsPart11Item3 : case5RowOk ((7,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart11Item3 : decide (((7,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57 (by decide))

theorem case5SourceBlock7RowsPart11 : case5RowsForBlock7Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part11, List.all_cons, List.all_nil, case5SourceBlock7RowsPart11Item0, case5SourceBlock7RowsPart11Item1, case5SourceBlock7RowsPart11Item2, case5SourceBlock7RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart11 :
    case5RowsForBlock7Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart11Item0 (case5BoolAndTrue case5SourceBlock7KeysPart11Item1 (case5BoolAndTrue case5SourceBlock7KeysPart11Item2 (case5BoolAndTrue case5SourceBlock7KeysPart11Item3 rfl))))

private theorem case5SourceBlock7RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry58.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry59.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry61.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry62.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry65.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry67.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry68.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry69.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart12Item0 : case5RowOk ((7,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart12Item0 : decide (((7,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry58 case5BEntryMem58 (by decide))

theorem case5SourceBlock7RowsPart12Item1 : case5RowOk ((7,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry59 case5BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart12Item1 : decide (((7,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry59 case5BEntryMem59 (by decide))

theorem case5SourceBlock7RowsPart12Item2 : case5RowOk ((7,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart12Item2 : decide (((7,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry61 case5BEntryMem61 (by decide))

theorem case5SourceBlock7RowsPart12Item3 : case5RowOk ((7,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry62 case5BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart12Item3 : decide (((7,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry62 case5BEntryMem62 (by decide))

theorem case5SourceBlock7RowsPart12 : case5RowsForBlock7Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part12, List.all_cons, List.all_nil, case5SourceBlock7RowsPart12Item0, case5SourceBlock7RowsPart12Item1, case5SourceBlock7RowsPart12Item2, case5SourceBlock7RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart12 :
    case5RowsForBlock7Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart12Item0 (case5BoolAndTrue case5SourceBlock7KeysPart12Item1 (case5BoolAndTrue case5SourceBlock7KeysPart12Item2 (case5BoolAndTrue case5SourceBlock7KeysPart12Item3 rfl))))

theorem case5SourceBlock7RowsPart13Item0 : case5RowOk ((7,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry65 case5BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart13Item0 : decide (((7,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry65 case5BEntryMem65 (by decide))

theorem case5SourceBlock7RowsPart13Item1 : case5RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart13Item1 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock7RowsPart13Item2 : case5RowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart13Item2 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock7RowsPart13Item3 : case5RowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart13Item3 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock7RowsPart13 : case5RowsForBlock7Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part13, List.all_cons, List.all_nil, case5SourceBlock7RowsPart13Item0, case5SourceBlock7RowsPart13Item1, case5SourceBlock7RowsPart13Item2, case5SourceBlock7RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart13 :
    case5RowsForBlock7Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart13Item0 (case5BoolAndTrue case5SourceBlock7KeysPart13Item1 (case5BoolAndTrue case5SourceBlock7KeysPart13Item2 (case5BoolAndTrue case5SourceBlock7KeysPart13Item3 rfl))))

private theorem case5SourceBlock7RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry70.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry71.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry74.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry75.2))) && (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry76.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry79.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry89.2)))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart14Item0 : case5RowOk ((7,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock7KeysPart14Item0 : decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry70 case5BEntryMem70 (by decide))

theorem case5SourceBlock7RowsPart14Item1 : case5RowOk ((7,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock7KeysPart14Item1 : decide (((7,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry71 case5BEntryMem71 (by decide))

theorem case5SourceBlock7RowsPart14Item2 : case5RowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock7KeysPart14Item2 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock7RowsPart14Item3 : case5RowOk ((7,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock7KeysPart14Item3 : decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry75 case5BEntryMem75 (by decide))

theorem case5SourceBlock7RowsPart14 : case5RowsForBlock7Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part14, List.all_cons, List.all_nil, case5SourceBlock7RowsPart14Item0, case5SourceBlock7RowsPart14Item1, case5SourceBlock7RowsPart14Item2, case5SourceBlock7RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart14 :
    case5RowsForBlock7Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart14Item0 (case5BoolAndTrue case5SourceBlock7KeysPart14Item1 (case5BoolAndTrue case5SourceBlock7KeysPart14Item2 (case5BoolAndTrue case5SourceBlock7KeysPart14Item3 rfl))))

theorem case5SourceBlock7RowsPart15Item0 : case5RowOk ((7,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock7KeysPart15Item0 : decide (((7,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry76 case5BEntryMem76 (by decide))

theorem case5SourceBlock7RowsPart15Item1 : case5RowOk ((7,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock7KeysPart15Item1 : decide (((7,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry79 case5BEntryMem79 (by decide))

theorem case5SourceBlock7RowsPart15Item2 : case5RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock7KeysPart15Item2 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock7RowsPart15Item3 : case5RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock7KeysPart15Item3 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock7RowsPart15 : case5RowsForBlock7Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part15, List.all_cons, List.all_nil, case5SourceBlock7RowsPart15Item0, case5SourceBlock7RowsPart15Item1, case5SourceBlock7RowsPart15Item2, case5SourceBlock7RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart15 :
    case5RowsForBlock7Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart15Item0 (case5BoolAndTrue case5SourceBlock7KeysPart15Item1 (case5BoolAndTrue case5SourceBlock7KeysPart15Item2 (case5BoolAndTrue case5SourceBlock7KeysPart15Item3 rfl))))

private theorem case5SourceBlock7RowsPart16Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 7) case5BEntry94.2))) = true := by decide +kernel

theorem case5SourceBlock7RowsPart16Item0 : case5RowOk ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart16Item0_batch).1).1)
theorem case5SourceBlock7KeysPart16Item0 : decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock7RowsPart16Item1 : case5RowOk ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart16Item0_batch).1).2)
theorem case5SourceBlock7KeysPart16Item1 : decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock7RowsPart16Item2 : case5RowOk ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart16Item0_batch).2).1)
theorem case5SourceBlock7KeysPart16Item2 : decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock7RowsPart16Item3 : case5RowOk ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock7RowsPart16Item0_batch).2).2)
theorem case5SourceBlock7KeysPart16Item3 : decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock7RowsPart16 : case5RowsForBlock7Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock7Part16, List.all_cons, List.all_nil, case5SourceBlock7RowsPart16Item0, case5SourceBlock7RowsPart16Item1, case5SourceBlock7RowsPart16Item2, case5SourceBlock7RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock7KeysPart16 :
    case5RowsForBlock7Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock7KeysPart16Item0 (case5BoolAndTrue case5SourceBlock7KeysPart16Item1 (case5BoolAndTrue case5SourceBlock7KeysPart16Item2 (case5BoolAndTrue case5SourceBlock7KeysPart16Item3 rfl))))

theorem case5SourceBlock7Rows :
    case5RangeCheck case5ActualBlockRowsOK 7 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock7.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock7RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock7RowsPart0 p hp

theorem case5SourceBlock7Keys :
    case5RangeCheck case5ActualBlockKeysOK 7 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock7KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock7KeysPart0 p hp


theorem case5SourceBlock8Enum :
    case5RangeCheck case5RowBlockCheck 8 1 = true :=
  case5BoundedRows_check 8 (by decide +kernel)

private theorem case5SourceBlock8RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock8RowsPart0Item0 : case5RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock8KeysPart0Item0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock8RowsPart0Item1 : case5RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock8KeysPart0Item1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock8RowsPart0Item2 : case5RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock8KeysPart0Item2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock8RowsPart0Item3 : case5RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock8KeysPart0Item3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock8RowsPart0 : case5RowsForBlock8Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part0, List.all_cons, List.all_nil, case5SourceBlock8RowsPart0Item0, case5SourceBlock8RowsPart0Item1, case5SourceBlock8RowsPart0Item2, case5SourceBlock8RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart0 :
    case5RowsForBlock8Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart0Item0 (case5BoolAndTrue case5SourceBlock8KeysPart0Item1 (case5BoolAndTrue case5SourceBlock8KeysPart0Item2 (case5BoolAndTrue case5SourceBlock8KeysPart0Item3 rfl))))

theorem case5SourceBlock8RowsPart1Item0 : case5RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock8KeysPart1Item0 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock8RowsPart1Item1 : case5RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock8KeysPart1Item1 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock8RowsPart1Item2 : case5RowOk ((8,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock8KeysPart1Item2 : decide (((8,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock8RowsPart1Item3 : case5RowOk ((8,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock8KeysPart1Item3 : decide (((8,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock8RowsPart1 : case5RowsForBlock8Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part1, List.all_cons, List.all_nil, case5SourceBlock8RowsPart1Item0, case5SourceBlock8RowsPart1Item1, case5SourceBlock8RowsPart1Item2, case5SourceBlock8RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart1 :
    case5RowsForBlock8Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart1Item0 (case5BoolAndTrue case5SourceBlock8KeysPart1Item1 (case5BoolAndTrue case5SourceBlock8KeysPart1Item2 (case5BoolAndTrue case5SourceBlock8KeysPart1Item3 rfl))))

private theorem case5SourceBlock8RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry12.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry14.2))) && (((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry15.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry16.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry21.2)))) = true := by decide +kernel

theorem case5SourceBlock8RowsPart2Item0 : case5RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock8KeysPart2Item0 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock8RowsPart2Item1 : case5RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock8KeysPart2Item1 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock8RowsPart2Item2 : case5RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock8KeysPart2Item2 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock8RowsPart2Item3 : case5RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock8KeysPart2Item3 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock8RowsPart2 : case5RowsForBlock8Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part2, List.all_cons, List.all_nil, case5SourceBlock8RowsPart2Item0, case5SourceBlock8RowsPart2Item1, case5SourceBlock8RowsPart2Item2, case5SourceBlock8RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart2 :
    case5RowsForBlock8Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart2Item0 (case5BoolAndTrue case5SourceBlock8KeysPart2Item1 (case5BoolAndTrue case5SourceBlock8KeysPart2Item2 (case5BoolAndTrue case5SourceBlock8KeysPart2Item3 rfl))))

theorem case5SourceBlock8RowsPart3Item0 : case5RowOk ((8,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock8KeysPart3Item0 : decide (((8,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock8RowsPart3Item1 : case5RowOk ((8,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock8KeysPart3Item1 : decide (((8,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock8RowsPart3Item2 : case5RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock8KeysPart3Item2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock8RowsPart3Item3 : case5RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock8KeysPart3Item3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock8RowsPart3 : case5RowsForBlock8Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part3, List.all_cons, List.all_nil, case5SourceBlock8RowsPart3Item0, case5SourceBlock8RowsPart3Item1, case5SourceBlock8RowsPart3Item2, case5SourceBlock8RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart3 :
    case5RowsForBlock8Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart3Item0 (case5BoolAndTrue case5SourceBlock8KeysPart3Item1 (case5BoolAndTrue case5SourceBlock8KeysPart3Item2 (case5BoolAndTrue case5SourceBlock8KeysPart3Item3 rfl))))

private theorem case5SourceBlock8RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry23.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry27.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry28.2))) && (((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry44.2)))) = true := by decide +kernel

theorem case5SourceBlock8RowsPart4Item0 : case5RowOk ((8,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock8KeysPart4Item0 : decide (((8,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock8RowsPart4Item1 : case5RowOk ((8,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock8KeysPart4Item1 : decide (((8,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock8RowsPart4Item2 : case5RowOk ((8,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock8KeysPart4Item2 : decide (((8,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock8RowsPart4Item3 : case5RowOk ((8,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock8KeysPart4Item3 : decide (((8,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock8RowsPart4 : case5RowsForBlock8Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part4, List.all_cons, List.all_nil, case5SourceBlock8RowsPart4Item0, case5SourceBlock8RowsPart4Item1, case5SourceBlock8RowsPart4Item2, case5SourceBlock8RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart4 :
    case5RowsForBlock8Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart4Item0 (case5BoolAndTrue case5SourceBlock8KeysPart4Item1 (case5BoolAndTrue case5SourceBlock8KeysPart4Item2 (case5BoolAndTrue case5SourceBlock8KeysPart4Item3 rfl))))

theorem case5SourceBlock8RowsPart5Item0 : case5RowOk ((8,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock8KeysPart5Item0 : decide (((8,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock8RowsPart5Item1 : case5RowOk ((8,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock8KeysPart5Item1 : decide (((8,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock8RowsPart5Item2 : case5RowOk ((8,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock8KeysPart5Item2 : decide (((8,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock8RowsPart5Item3 : case5RowOk ((8,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock8KeysPart5Item3 : decide (((8,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock8RowsPart5 : case5RowsForBlock8Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part5, List.all_cons, List.all_nil, case5SourceBlock8RowsPart5Item0, case5SourceBlock8RowsPart5Item1, case5SourceBlock8RowsPart5Item2, case5SourceBlock8RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart5 :
    case5RowsForBlock8Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart5Item0 (case5BoolAndTrue case5SourceBlock8KeysPart5Item1 (case5BoolAndTrue case5SourceBlock8KeysPart5Item2 (case5BoolAndTrue case5SourceBlock8KeysPart5Item3 rfl))))

private theorem case5SourceBlock8RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry67.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry68.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry69.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry74.2))) && (((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry91.2)))) = true := by decide +kernel

theorem case5SourceBlock8RowsPart6Item0 : case5RowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock8KeysPart6Item0 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock8RowsPart6Item1 : case5RowOk ((8,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock8KeysPart6Item1 : decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry68 case5BEntryMem68 (by decide))

theorem case5SourceBlock8RowsPart6Item2 : case5RowOk ((8,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock8KeysPart6Item2 : decide (((8,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry69 case5BEntryMem69 (by decide))

theorem case5SourceBlock8RowsPart6Item3 : case5RowOk ((8,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock8KeysPart6Item3 : decide (((8,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry74 case5BEntryMem74 (by decide))

theorem case5SourceBlock8RowsPart6 : case5RowsForBlock8Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part6, List.all_cons, List.all_nil, case5SourceBlock8RowsPart6Item0, case5SourceBlock8RowsPart6Item1, case5SourceBlock8RowsPart6Item2, case5SourceBlock8RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart6 :
    case5RowsForBlock8Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart6Item0 (case5BoolAndTrue case5SourceBlock8KeysPart6Item1 (case5BoolAndTrue case5SourceBlock8KeysPart6Item2 (case5BoolAndTrue case5SourceBlock8KeysPart6Item3 rfl))))

theorem case5SourceBlock8RowsPart7Item0 : case5RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock8KeysPart7Item0 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock8RowsPart7Item1 : case5RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock8KeysPart7Item1 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock8RowsPart7Item2 : case5RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock8KeysPart7Item2 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock8RowsPart7Item3 : case5RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock8KeysPart7Item3 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock8RowsPart7 : case5RowsForBlock8Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part7, List.all_cons, List.all_nil, case5SourceBlock8RowsPart7Item0, case5SourceBlock8RowsPart7Item1, case5SourceBlock8RowsPart7Item2, case5SourceBlock8RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart7 :
    case5RowsForBlock8Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart7Item0 (case5BoolAndTrue case5SourceBlock8KeysPart7Item1 (case5BoolAndTrue case5SourceBlock8KeysPart7Item2 (case5BoolAndTrue case5SourceBlock8KeysPart7Item3 rfl))))

private theorem case5SourceBlock8RowsPart8Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry94.2) && ((sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 8) case5BEntry96.2)))) = true := by decide +kernel

theorem case5SourceBlock8RowsPart8Item0 : case5RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart8Item0_batch).1).1)
theorem case5SourceBlock8KeysPart8Item0 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock8RowsPart8Item1 : case5RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart8Item0_batch).1).2)
theorem case5SourceBlock8KeysPart8Item1 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock8RowsPart8Item2 : case5RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart8Item0_batch).2).1)
theorem case5SourceBlock8KeysPart8Item2 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock8RowsPart8Item3 : case5RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock8KeysPart8Item3 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock8RowsPart8 : case5RowsForBlock8Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part8, List.all_cons, List.all_nil, case5SourceBlock8RowsPart8Item0, case5SourceBlock8RowsPart8Item1, case5SourceBlock8RowsPart8Item2, case5SourceBlock8RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock8KeysPart8 :
    case5RowsForBlock8Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart8Item0 (case5BoolAndTrue case5SourceBlock8KeysPart8Item1 (case5BoolAndTrue case5SourceBlock8KeysPart8Item2 (case5BoolAndTrue case5SourceBlock8KeysPart8Item3 rfl))))

theorem case5SourceBlock8RowsPart9Item0 : case5RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock8RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock8KeysPart9Item0 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock8RowsPart9 : case5RowsForBlock8Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock8Part9, List.all_cons, List.all_nil, case5SourceBlock8RowsPart9Item0, Bool.true_and]

theorem case5SourceBlock8KeysPart9 :
    case5RowsForBlock8Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock8KeysPart9Item0 rfl)

theorem case5SourceBlock8Rows :
    case5RangeCheck case5ActualBlockRowsOK 8 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock8.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock8RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock8RowsPart0 p hp

theorem case5SourceBlock8Keys :
    case5RangeCheck case5ActualBlockKeysOK 8 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock8KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock8KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
