module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock9Enum :
    case5RangeCheck case5RowBlockCheck 9 1 = true :=
  case5BoundedRows_check 9 (by decide +kernel)

private theorem case5SourceBlock9RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry12.2)))) = true := by decide +kernel

theorem case5SourceBlock9RowsPart0Item0 : case5RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock9KeysPart0Item0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock9RowsPart0Item1 : case5RowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock9KeysPart0Item1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock9RowsPart0Item2 : case5RowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock9KeysPart0Item2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock9RowsPart0Item3 : case5RowOk ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock9KeysPart0Item3 : decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock9RowsPart0 : case5RowsForBlock9Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part0, List.all_cons, List.all_nil, case5SourceBlock9RowsPart0Item0, case5SourceBlock9RowsPart0Item1, case5SourceBlock9RowsPart0Item2, case5SourceBlock9RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart0 :
    case5RowsForBlock9Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart0Item0 (case5BoolAndTrue case5SourceBlock9KeysPart0Item1 (case5BoolAndTrue case5SourceBlock9KeysPart0Item2 (case5BoolAndTrue case5SourceBlock9KeysPart0Item3 rfl))))

theorem case5SourceBlock9RowsPart1Item0 : case5RowOk ((9,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock9KeysPart1Item0 : decide (((9,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock9RowsPart1Item1 : case5RowOk ((9,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock9KeysPart1Item1 : decide (((9,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock9RowsPart1Item2 : case5RowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock9KeysPart1Item2 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock9RowsPart1Item3 : case5RowOk ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock9KeysPart1Item3 : decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock9RowsPart1 : case5RowsForBlock9Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part1, List.all_cons, List.all_nil, case5SourceBlock9RowsPart1Item0, case5SourceBlock9RowsPart1Item1, case5SourceBlock9RowsPart1Item2, case5SourceBlock9RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart1 :
    case5RowsForBlock9Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart1Item0 (case5BoolAndTrue case5SourceBlock9KeysPart1Item1 (case5BoolAndTrue case5SourceBlock9KeysPart1Item2 (case5BoolAndTrue case5SourceBlock9KeysPart1Item3 rfl))))

private theorem case5SourceBlock9RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry14.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry21.2))) && (((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry67.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry90.2)))) = true := by decide +kernel

theorem case5SourceBlock9RowsPart2Item0 : case5RowOk ((9,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock9KeysPart2Item0 : decide (((9,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock9RowsPart2Item1 : case5RowOk ((9,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock9KeysPart2Item1 : decide (((9,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock9RowsPart2Item2 : case5RowOk ((9,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock9KeysPart2Item2 : decide (((9,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock9RowsPart2Item3 : case5RowOk ((9,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock9KeysPart2Item3 : decide (((9,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock9RowsPart2 : case5RowsForBlock9Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part2, List.all_cons, List.all_nil, case5SourceBlock9RowsPart2Item0, case5SourceBlock9RowsPart2Item1, case5SourceBlock9RowsPart2Item2, case5SourceBlock9RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart2 :
    case5RowsForBlock9Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart2Item0 (case5BoolAndTrue case5SourceBlock9KeysPart2Item1 (case5BoolAndTrue case5SourceBlock9KeysPart2Item2 (case5BoolAndTrue case5SourceBlock9KeysPart2Item3 rfl))))

theorem case5SourceBlock9RowsPart3Item0 : case5RowOk ((9,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock9KeysPart3Item0 : decide (((9,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock9RowsPart3Item1 : case5RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock9KeysPart3Item1 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock9RowsPart3Item2 : case5RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock9KeysPart3Item2 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock9RowsPart3Item3 : case5RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock9KeysPart3Item3 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock9RowsPart3 : case5RowsForBlock9Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part3, List.all_cons, List.all_nil, case5SourceBlock9RowsPart3Item0, case5SourceBlock9RowsPart3Item1, case5SourceBlock9RowsPart3Item2, case5SourceBlock9RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart3 :
    case5RowsForBlock9Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart3Item0 (case5BoolAndTrue case5SourceBlock9KeysPart3Item1 (case5BoolAndTrue case5SourceBlock9KeysPart3Item2 (case5BoolAndTrue case5SourceBlock9KeysPart3Item3 rfl))))

private theorem case5SourceBlock9RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry92.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry98.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry93.2))) && (((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry95.2)) && ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry96.2)))) = true := by decide +kernel

theorem case5SourceBlock9RowsPart4Item0 : case5RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock9KeysPart4Item0 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock9RowsPart4Item1 : case5RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock9KeysPart4Item1 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock9RowsPart4Item2 : case5RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock9KeysPart4Item2 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock9RowsPart4Item3 : case5RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock9KeysPart4Item3 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock9RowsPart4 : case5RowsForBlock9Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part4, List.all_cons, List.all_nil, case5SourceBlock9RowsPart4Item0, case5SourceBlock9RowsPart4Item1, case5SourceBlock9RowsPart4Item2, case5SourceBlock9RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart4 :
    case5RowsForBlock9Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart4Item0 (case5BoolAndTrue case5SourceBlock9KeysPart4Item1 (case5BoolAndTrue case5SourceBlock9KeysPart4Item2 (case5BoolAndTrue case5SourceBlock9KeysPart4Item3 rfl))))

theorem case5SourceBlock9RowsPart5Item0 : case5RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock9KeysPart5Item0 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock9RowsPart5Item1 : case5RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock9KeysPart5Item1 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock9RowsPart5Item2 : case5RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock9KeysPart5Item2 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock9RowsPart5Item3 : case5RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock9RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock9KeysPart5Item3 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock9RowsPart5 : case5RowsForBlock9Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part5, List.all_cons, List.all_nil, case5SourceBlock9RowsPart5Item0, case5SourceBlock9RowsPart5Item1, case5SourceBlock9RowsPart5Item2, case5SourceBlock9RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock9KeysPart5 :
    case5RowsForBlock9Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart5Item0 (case5BoolAndTrue case5SourceBlock9KeysPart5Item1 (case5BoolAndTrue case5SourceBlock9KeysPart5Item2 (case5BoolAndTrue case5SourceBlock9KeysPart5Item3 rfl))))

private theorem case5SourceBlock9RowsPart6Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry100.2) && (sparseRow (case5LookupBlock case5BlockCache 9) case5BEntry97.2)) = true := by decide +kernel

theorem case5SourceBlock9RowsPart6Item0 : case5RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock9RowsPart6Item0_batch).1)
theorem case5SourceBlock9KeysPart6Item0 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock9RowsPart6Item1 : case5RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock9RowsPart6Item0_batch).2)
theorem case5SourceBlock9KeysPart6Item1 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock9RowsPart6 : case5RowsForBlock9Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock9Part6, List.all_cons, List.all_nil, case5SourceBlock9RowsPart6Item0, case5SourceBlock9RowsPart6Item1, Bool.true_and]

theorem case5SourceBlock9KeysPart6 :
    case5RowsForBlock9Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock9KeysPart6Item0 (case5BoolAndTrue case5SourceBlock9KeysPart6Item1 rfl))

theorem case5SourceBlock9Rows :
    case5RangeCheck case5ActualBlockRowsOK 9 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock9.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock9RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock9RowsPart0 p hp

theorem case5SourceBlock9Keys :
    case5RangeCheck case5ActualBlockKeysOK 9 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock9KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock9KeysPart0 p hp


theorem case5SourceBlock10Enum :
    case5RangeCheck case5RowBlockCheck 10 1 = true :=
  case5BoundedRows_check 10 (by decide +kernel)

private theorem case5SourceBlock10RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry12.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry89.2)))) = true := by decide +kernel

theorem case5SourceBlock10RowsPart0Item0 : case5RowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock10KeysPart0Item0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock10RowsPart0Item1 : case5RowOk ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock10KeysPart0Item1 : decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock10RowsPart0Item2 : case5RowOk ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock10KeysPart0Item2 : decide (((10,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock10RowsPart0Item3 : case5RowOk ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock10KeysPart0Item3 : decide (((10,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock10RowsPart0 : case5RowsForBlock10Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part0, List.all_cons, List.all_nil, case5SourceBlock10RowsPart0Item0, case5SourceBlock10RowsPart0Item1, case5SourceBlock10RowsPart0Item2, case5SourceBlock10RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart0 :
    case5RowsForBlock10Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart0Item0 (case5BoolAndTrue case5SourceBlock10KeysPart0Item1 (case5BoolAndTrue case5SourceBlock10KeysPart0Item2 (case5BoolAndTrue case5SourceBlock10KeysPart0Item3 rfl))))

theorem case5SourceBlock10RowsPart1Item0 : case5RowOk ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock10KeysPart1Item0 : decide (((10,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock10RowsPart1Item1 : case5RowOk ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock10KeysPart1Item1 : decide (((10,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock10RowsPart1Item2 : case5RowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock10KeysPart1Item2 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock10RowsPart1Item3 : case5RowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock10KeysPart1Item3 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock10RowsPart1 : case5RowsForBlock10Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part1, List.all_cons, List.all_nil, case5SourceBlock10RowsPart1Item0, case5SourceBlock10RowsPart1Item1, case5SourceBlock10RowsPart1Item2, case5SourceBlock10RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart1 :
    case5RowsForBlock10Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart1Item0 (case5BoolAndTrue case5SourceBlock10KeysPart1Item1 (case5BoolAndTrue case5SourceBlock10KeysPart1Item2 (case5BoolAndTrue case5SourceBlock10KeysPart1Item3 rfl))))

private theorem case5SourceBlock10RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry98.2))) && (((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock10RowsPart2Item0 : case5RowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock10KeysPart2Item0 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock10RowsPart2Item1 : case5RowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock10KeysPart2Item1 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock10RowsPart2Item2 : case5RowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock10KeysPart2Item2 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock10RowsPart2Item3 : case5RowOk ((10,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock10KeysPart2Item3 : decide (((10,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock10RowsPart2 : case5RowsForBlock10Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part2, List.all_cons, List.all_nil, case5SourceBlock10RowsPart2Item0, case5SourceBlock10RowsPart2Item1, case5SourceBlock10RowsPart2Item2, case5SourceBlock10RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart2 :
    case5RowsForBlock10Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart2Item0 (case5BoolAndTrue case5SourceBlock10KeysPart2Item1 (case5BoolAndTrue case5SourceBlock10KeysPart2Item2 (case5BoolAndTrue case5SourceBlock10KeysPart2Item3 rfl))))

theorem case5SourceBlock10RowsPart3Item0 : case5RowOk ((10,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock10KeysPart3Item0 : decide (((10,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock10RowsPart3Item1 : case5RowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock10KeysPart3Item1 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock10RowsPart3Item2 : case5RowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock10KeysPart3Item2 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock10RowsPart3Item3 : case5RowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock10KeysPart3Item3 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock10RowsPart3 : case5RowsForBlock10Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part3, List.all_cons, List.all_nil, case5SourceBlock10RowsPart3Item0, case5SourceBlock10RowsPart3Item1, case5SourceBlock10RowsPart3Item2, case5SourceBlock10RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart3 :
    case5RowsForBlock10Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart3Item0 (case5BoolAndTrue case5SourceBlock10KeysPart3Item1 (case5BoolAndTrue case5SourceBlock10KeysPart3Item2 (case5BoolAndTrue case5SourceBlock10KeysPart3Item3 rfl))))

private theorem case5SourceBlock10RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry103.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry100.2))) && (((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry105.2)) && ((sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry97.2)))) = true := by decide +kernel

theorem case5SourceBlock10RowsPart4Item0 : case5RowOk ((10,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock10KeysPart4Item0 : decide (((10,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock10RowsPart4Item1 : case5RowOk ((10,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock10KeysPart4Item1 : decide (((10,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock10RowsPart4Item2 : case5RowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock10KeysPart4Item2 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock10RowsPart4Item3 : case5RowOk ((10,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock10KeysPart4Item3 : decide (((10,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock10RowsPart4 : case5RowsForBlock10Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part4, List.all_cons, List.all_nil, case5SourceBlock10RowsPart4Item0, case5SourceBlock10RowsPart4Item1, case5SourceBlock10RowsPart4Item2, case5SourceBlock10RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart4 :
    case5RowsForBlock10Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart4Item0 (case5BoolAndTrue case5SourceBlock10KeysPart4Item1 (case5BoolAndTrue case5SourceBlock10KeysPart4Item2 (case5BoolAndTrue case5SourceBlock10KeysPart4Item3 rfl))))

theorem case5SourceBlock10RowsPart5Item0 : case5RowOk ((10,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock10KeysPart5Item0 : decide (((10,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock10RowsPart5Item1 : case5RowOk ((10,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock10KeysPart5Item1 : decide (((10,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock10RowsPart5Item2 : case5RowOk ((10,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock10KeysPart5Item2 : decide (((10,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock10RowsPart5Item3 : case5RowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock10RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock10KeysPart5Item3 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock10RowsPart5 : case5RowsForBlock10Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part5, List.all_cons, List.all_nil, case5SourceBlock10RowsPart5Item0, case5SourceBlock10RowsPart5Item1, case5SourceBlock10RowsPart5Item2, case5SourceBlock10RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock10KeysPart5 :
    case5RowsForBlock10Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart5Item0 (case5BoolAndTrue case5SourceBlock10KeysPart5Item1 (case5BoolAndTrue case5SourceBlock10KeysPart5Item2 (case5BoolAndTrue case5SourceBlock10KeysPart5Item3 rfl))))

private theorem case5SourceBlock10RowsPart6Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 10) case5BEntry101.2) = true := by decide +kernel

theorem case5SourceBlock10RowsPart6Item0 : case5RowOk ((10,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((10,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero case5SourceBlock10RowsPart6Item0_batch)
theorem case5SourceBlock10KeysPart6Item0 : decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((10,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock10RowsPart6 : case5RowsForBlock10Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock10Part6, List.all_cons, List.all_nil, case5SourceBlock10RowsPart6Item0, Bool.true_and]

theorem case5SourceBlock10KeysPart6 :
    case5RowsForBlock10Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock10KeysPart6Item0 rfl)

theorem case5SourceBlock10Rows :
    case5RangeCheck case5ActualBlockRowsOK 10 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock10.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock10 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock10RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock10RowsPart0 p hp

theorem case5SourceBlock10Keys :
    case5RangeCheck case5ActualBlockKeysOK 10 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock10 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock10KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock10KeysPart0 p hp


theorem case5SourceBlock11Enum :
    case5RangeCheck case5RowBlockCheck 11 1 = true :=
  case5BoundedRows_check 11 (by decide +kernel)

private theorem case5SourceBlock11RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry89.2))) && (((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry98.2)))) = true := by decide +kernel

theorem case5SourceBlock11RowsPart0Item0 : case5RowOk ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock11KeysPart0Item0 : decide (((11,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock11RowsPart0Item1 : case5RowOk ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock11KeysPart0Item1 : decide (((11,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock11RowsPart0Item2 : case5RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock11KeysPart0Item2 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock11RowsPart0Item3 : case5RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock11KeysPart0Item3 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock11RowsPart0 : case5RowsForBlock11Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part0, List.all_cons, List.all_nil, case5SourceBlock11RowsPart0Item0, case5SourceBlock11RowsPart0Item1, case5SourceBlock11RowsPart0Item2, case5SourceBlock11RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart0 :
    case5RowsForBlock11Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart0Item0 (case5BoolAndTrue case5SourceBlock11KeysPart0Item1 (case5BoolAndTrue case5SourceBlock11KeysPart0Item2 (case5BoolAndTrue case5SourceBlock11KeysPart0Item3 rfl))))

theorem case5SourceBlock11RowsPart1Item0 : case5RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock11KeysPart1Item0 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock11RowsPart1Item1 : case5RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock11KeysPart1Item1 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock11RowsPart1Item2 : case5RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock11KeysPart1Item2 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock11RowsPart1Item3 : case5RowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock11KeysPart1Item3 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock11RowsPart1 : case5RowsForBlock11Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part1, List.all_cons, List.all_nil, case5SourceBlock11RowsPart1Item0, case5SourceBlock11RowsPart1Item1, case5SourceBlock11RowsPart1Item2, case5SourceBlock11RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart1 :
    case5RowsForBlock11Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart1Item0 (case5BoolAndTrue case5SourceBlock11KeysPart1Item1 (case5BoolAndTrue case5SourceBlock11KeysPart1Item2 (case5BoolAndTrue case5SourceBlock11KeysPart1Item3 rfl))))

private theorem case5SourceBlock11RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry108.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry94.2))) && (((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry109.2)))) = true := by decide +kernel

theorem case5SourceBlock11RowsPart2Item0 : case5RowOk ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock11KeysPart2Item0 : decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock11RowsPart2Item1 : case5RowOk ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock11KeysPart2Item1 : decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock11RowsPart2Item2 : case5RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock11KeysPart2Item2 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock11RowsPart2Item3 : case5RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock11KeysPart2Item3 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock11RowsPart2 : case5RowsForBlock11Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part2, List.all_cons, List.all_nil, case5SourceBlock11RowsPart2Item0, case5SourceBlock11RowsPart2Item1, case5SourceBlock11RowsPart2Item2, case5SourceBlock11RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart2 :
    case5RowsForBlock11Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart2Item0 (case5BoolAndTrue case5SourceBlock11KeysPart2Item1 (case5BoolAndTrue case5SourceBlock11KeysPart2Item2 (case5BoolAndTrue case5SourceBlock11KeysPart2Item3 rfl))))

theorem case5SourceBlock11RowsPart3Item0 : case5RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock11KeysPart3Item0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock11RowsPart3Item1 : case5RowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock11KeysPart3Item1 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock11RowsPart3Item2 : case5RowOk ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock11KeysPart3Item2 : decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock11RowsPart3Item3 : case5RowOk ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock11KeysPart3Item3 : decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock11RowsPart3 : case5RowsForBlock11Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part3, List.all_cons, List.all_nil, case5SourceBlock11RowsPart3Item0, case5SourceBlock11RowsPart3Item1, case5SourceBlock11RowsPart3Item2, case5SourceBlock11RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart3 :
    case5RowsForBlock11Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart3Item0 (case5BoolAndTrue case5SourceBlock11KeysPart3Item1 (case5BoolAndTrue case5SourceBlock11KeysPart3Item2 (case5BoolAndTrue case5SourceBlock11KeysPart3Item3 rfl))))

private theorem case5SourceBlock11RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry110.2))) && (((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry111.2)) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry113.2)))) = true := by decide +kernel

theorem case5SourceBlock11RowsPart4Item0 : case5RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock11KeysPart4Item0 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock11RowsPart4Item1 : case5RowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock11KeysPart4Item1 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock11RowsPart4Item2 : case5RowOk ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock11KeysPart4Item2 : decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock11RowsPart4Item3 : case5RowOk ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock11KeysPart4Item3 : decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock11RowsPart4 : case5RowsForBlock11Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part4, List.all_cons, List.all_nil, case5SourceBlock11RowsPart4Item0, case5SourceBlock11RowsPart4Item1, case5SourceBlock11RowsPart4Item2, case5SourceBlock11RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart4 :
    case5RowsForBlock11Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart4Item0 (case5BoolAndTrue case5SourceBlock11KeysPart4Item1 (case5BoolAndTrue case5SourceBlock11KeysPart4Item2 (case5BoolAndTrue case5SourceBlock11KeysPart4Item3 rfl))))

theorem case5SourceBlock11RowsPart5Item0 : case5RowOk ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock11KeysPart5Item0 : decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock11RowsPart5Item1 : case5RowOk ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock11KeysPart5Item1 : decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock11RowsPart5Item2 : case5RowOk ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock11KeysPart5Item2 : decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock11RowsPart5Item3 : case5RowOk ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock11KeysPart5Item3 : decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock11RowsPart5 : case5RowsForBlock11Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part5, List.all_cons, List.all_nil, case5SourceBlock11RowsPart5Item0, case5SourceBlock11RowsPart5Item1, case5SourceBlock11RowsPart5Item2, case5SourceBlock11RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart5 :
    case5RowsForBlock11Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart5Item0 (case5BoolAndTrue case5SourceBlock11KeysPart5Item1 (case5BoolAndTrue case5SourceBlock11KeysPart5Item2 (case5BoolAndTrue case5SourceBlock11KeysPart5Item3 rfl))))

private theorem case5SourceBlock11RowsPart6Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry121.2) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry123.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry97.2))) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry101.2) && ((sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry106.2) && (sparseRow (case5LookupBlock case5BlockCache 11) case5BEntry107.2)))) = true := by decide +kernel

theorem case5SourceBlock11RowsPart6Item0 : case5RowOk ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).1).1)
theorem case5SourceBlock11KeysPart6Item0 : decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock11RowsPart6Item1 : case5RowOk ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock11KeysPart6Item1 : decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock11RowsPart6Item2 : case5RowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock11KeysPart6Item2 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock11RowsPart6Item3 : case5RowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).2).1)
theorem case5SourceBlock11KeysPart6Item3 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock11RowsPart6 : case5RowsForBlock11Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part6, List.all_cons, List.all_nil, case5SourceBlock11RowsPart6Item0, case5SourceBlock11RowsPart6Item1, case5SourceBlock11RowsPart6Item2, case5SourceBlock11RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock11KeysPart6 :
    case5RowsForBlock11Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart6Item0 (case5BoolAndTrue case5SourceBlock11KeysPart6Item1 (case5BoolAndTrue case5SourceBlock11KeysPart6Item2 (case5BoolAndTrue case5SourceBlock11KeysPart6Item3 rfl))))

theorem case5SourceBlock11RowsPart7Item0 : case5RowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock11KeysPart7Item0 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock11RowsPart7Item1 : case5RowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock11RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock11KeysPart7Item1 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((11,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock11RowsPart7 : case5RowsForBlock11Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock11Part7, List.all_cons, List.all_nil, case5SourceBlock11RowsPart7Item0, case5SourceBlock11RowsPart7Item1, Bool.true_and]

theorem case5SourceBlock11KeysPart7 :
    case5RowsForBlock11Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock11KeysPart7Item0 (case5BoolAndTrue case5SourceBlock11KeysPart7Item1 rfl))

theorem case5SourceBlock11Rows :
    case5RangeCheck case5ActualBlockRowsOK 11 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock11.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock11RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock11RowsPart0 p hp

theorem case5SourceBlock11Keys :
    case5RangeCheck case5ActualBlockKeysOK 11 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock11KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock11KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
