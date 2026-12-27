module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock3Enum :
    case5RangeCheck case5RowBlockCheck 3 1 = true :=
  case5BoundedRows_check 3 (by decide +kernel)

private theorem case5SourceBlock3RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry13.2)))) = true := by decide +kernel

theorem case5SourceBlock3RowsPart0Item0 : case5RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock3KeysPart0Item0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock3RowsPart0Item1 : case5RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock3KeysPart0Item1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock3RowsPart0Item2 : case5RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock3KeysPart0Item2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock3RowsPart0Item3 : case5RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock3KeysPart0Item3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock3RowsPart0 : case5RowsForBlock3Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part0, List.all_cons, List.all_nil, case5SourceBlock3RowsPart0Item0, case5SourceBlock3RowsPart0Item1, case5SourceBlock3RowsPart0Item2, case5SourceBlock3RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart0 :
    case5RowsForBlock3Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart0Item0 (case5BoolAndTrue case5SourceBlock3KeysPart0Item1 (case5BoolAndTrue case5SourceBlock3KeysPart0Item2 (case5BoolAndTrue case5SourceBlock3KeysPart0Item3 rfl))))

theorem case5SourceBlock3RowsPart1Item0 : case5RowOk ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock3KeysPart1Item0 : decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock3RowsPart1Item1 : case5RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock3KeysPart1Item1 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock3RowsPart1Item2 : case5RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock3KeysPart1Item2 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock3RowsPart1Item3 : case5RowOk ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock3KeysPart1Item3 : decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock3RowsPart1 : case5RowsForBlock3Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part1, List.all_cons, List.all_nil, case5SourceBlock3RowsPart1Item0, case5SourceBlock3RowsPart1Item1, case5SourceBlock3RowsPart1Item2, case5SourceBlock3RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart1 :
    case5RowsForBlock3Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart1Item0 (case5BoolAndTrue case5SourceBlock3KeysPart1Item1 (case5BoolAndTrue case5SourceBlock3KeysPart1Item2 (case5BoolAndTrue case5SourceBlock3KeysPart1Item3 rfl))))

private theorem case5SourceBlock3RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry67.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry89.2))) && (((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry98.2)))) = true := by decide +kernel

theorem case5SourceBlock3RowsPart2Item0 : case5RowOk ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock3KeysPart2Item0 : decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock3RowsPart2Item1 : case5RowOk ((3,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock3KeysPart2Item1 : decide (((3,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock3RowsPart2Item2 : case5RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock3KeysPart2Item2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock3RowsPart2Item3 : case5RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock3KeysPart2Item3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock3RowsPart2 : case5RowsForBlock3Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part2, List.all_cons, List.all_nil, case5SourceBlock3RowsPart2Item0, case5SourceBlock3RowsPart2Item1, case5SourceBlock3RowsPart2Item2, case5SourceBlock3RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart2 :
    case5RowsForBlock3Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart2Item0 (case5BoolAndTrue case5SourceBlock3KeysPart2Item1 (case5BoolAndTrue case5SourceBlock3KeysPart2Item2 (case5BoolAndTrue case5SourceBlock3KeysPart2Item3 rfl))))

theorem case5SourceBlock3RowsPart3Item0 : case5RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock3KeysPart3Item0 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock3RowsPart3Item1 : case5RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock3KeysPart3Item1 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock3RowsPart3Item2 : case5RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock3KeysPart3Item2 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock3RowsPart3Item3 : case5RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock3KeysPart3Item3 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock3RowsPart3 : case5RowsForBlock3Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part3, List.all_cons, List.all_nil, case5SourceBlock3RowsPart3Item0, case5SourceBlock3RowsPart3Item1, case5SourceBlock3RowsPart3Item2, case5SourceBlock3RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart3 :
    case5RowsForBlock3Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart3Item0 (case5BoolAndTrue case5SourceBlock3KeysPart3Item1 (case5BoolAndTrue case5SourceBlock3KeysPart3Item2 (case5BoolAndTrue case5SourceBlock3KeysPart3Item3 rfl))))

private theorem case5SourceBlock3RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry108.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry94.2))) && (((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry109.2)))) = true := by decide +kernel

theorem case5SourceBlock3RowsPart4Item0 : case5RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock3KeysPart4Item0 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock3RowsPart4Item1 : case5RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock3KeysPart4Item1 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock3RowsPart4Item2 : case5RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock3KeysPart4Item2 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock3RowsPart4Item3 : case5RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock3KeysPart4Item3 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock3RowsPart4 : case5RowsForBlock3Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part4, List.all_cons, List.all_nil, case5SourceBlock3RowsPart4Item0, case5SourceBlock3RowsPart4Item1, case5SourceBlock3RowsPart4Item2, case5SourceBlock3RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart4 :
    case5RowsForBlock3Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart4Item0 (case5BoolAndTrue case5SourceBlock3KeysPart4Item1 (case5BoolAndTrue case5SourceBlock3KeysPart4Item2 (case5BoolAndTrue case5SourceBlock3KeysPart4Item3 rfl))))

theorem case5SourceBlock3RowsPart5Item0 : case5RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock3KeysPart5Item0 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock3RowsPart5Item1 : case5RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock3KeysPart5Item1 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock3RowsPart5Item2 : case5RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock3KeysPart5Item2 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock3RowsPart5Item3 : case5RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock3KeysPart5Item3 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock3RowsPart5 : case5RowsForBlock3Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part5, List.all_cons, List.all_nil, case5SourceBlock3RowsPart5Item0, case5SourceBlock3RowsPart5Item1, case5SourceBlock3RowsPart5Item2, case5SourceBlock3RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart5 :
    case5RowsForBlock3Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart5Item0 (case5BoolAndTrue case5SourceBlock3KeysPart5Item1 (case5BoolAndTrue case5SourceBlock3KeysPart5Item2 (case5BoolAndTrue case5SourceBlock3KeysPart5Item3 rfl))))

private theorem case5SourceBlock3RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry110.2))) && (((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry111.2)) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry113.2)))) = true := by decide +kernel

theorem case5SourceBlock3RowsPart6Item0 : case5RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock3KeysPart6Item0 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock3RowsPart6Item1 : case5RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock3KeysPart6Item1 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock3RowsPart6Item2 : case5RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock3KeysPart6Item2 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock3RowsPart6Item3 : case5RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock3KeysPart6Item3 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock3RowsPart6 : case5RowsForBlock3Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part6, List.all_cons, List.all_nil, case5SourceBlock3RowsPart6Item0, case5SourceBlock3RowsPart6Item1, case5SourceBlock3RowsPart6Item2, case5SourceBlock3RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart6 :
    case5RowsForBlock3Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart6Item0 (case5BoolAndTrue case5SourceBlock3KeysPart6Item1 (case5BoolAndTrue case5SourceBlock3KeysPart6Item2 (case5BoolAndTrue case5SourceBlock3KeysPart6Item3 rfl))))

theorem case5SourceBlock3RowsPart7Item0 : case5RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock3KeysPart7Item0 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock3RowsPart7Item1 : case5RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock3KeysPart7Item1 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock3RowsPart7Item2 : case5RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock3KeysPart7Item2 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock3RowsPart7Item3 : case5RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock3KeysPart7Item3 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock3RowsPart7 : case5RowsForBlock3Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part7, List.all_cons, List.all_nil, case5SourceBlock3RowsPart7Item0, case5SourceBlock3RowsPart7Item1, case5SourceBlock3RowsPart7Item2, case5SourceBlock3RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart7 :
    case5RowsForBlock3Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart7Item0 (case5BoolAndTrue case5SourceBlock3KeysPart7Item1 (case5BoolAndTrue case5SourceBlock3KeysPart7Item2 (case5BoolAndTrue case5SourceBlock3KeysPart7Item3 rfl))))

private theorem case5SourceBlock3RowsPart8Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry97.2) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry101.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry106.2))) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry114.2) && ((sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry107.2) && (sparseRow (case5LookupBlock case5BlockCache 3) case5BEntry115.2)))) = true := by decide +kernel

theorem case5SourceBlock3RowsPart8Item0 : case5RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).1).1)
theorem case5SourceBlock3KeysPart8Item0 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock3RowsPart8Item1 : case5RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock3KeysPart8Item1 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock3RowsPart8Item2 : case5RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock3KeysPart8Item2 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock3RowsPart8Item3 : case5RowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).2).1)
theorem case5SourceBlock3KeysPart8Item3 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114 (by decide))

theorem case5SourceBlock3RowsPart8 : case5RowsForBlock3Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part8, List.all_cons, List.all_nil, case5SourceBlock3RowsPart8Item0, case5SourceBlock3RowsPart8Item1, case5SourceBlock3RowsPart8Item2, case5SourceBlock3RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock3KeysPart8 :
    case5RowsForBlock3Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart8Item0 (case5BoolAndTrue case5SourceBlock3KeysPart8Item1 (case5BoolAndTrue case5SourceBlock3KeysPart8Item2 (case5BoolAndTrue case5SourceBlock3KeysPart8Item3 rfl))))

theorem case5SourceBlock3RowsPart9Item0 : case5RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock3KeysPart9Item0 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock3RowsPart9Item1 : case5RowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock3RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock3KeysPart9Item1 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115 (by decide))

theorem case5SourceBlock3RowsPart9 : case5RowsForBlock3Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock3Part9, List.all_cons, List.all_nil, case5SourceBlock3RowsPart9Item0, case5SourceBlock3RowsPart9Item1, Bool.true_and]

theorem case5SourceBlock3KeysPart9 :
    case5RowsForBlock3Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock3KeysPart9Item0 (case5BoolAndTrue case5SourceBlock3KeysPart9Item1 rfl))

theorem case5SourceBlock3Rows :
    case5RangeCheck case5ActualBlockRowsOK 3 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock3.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock3RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock3RowsPart0 p hp

theorem case5SourceBlock3Keys :
    case5RangeCheck case5ActualBlockKeysOK 3 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock3 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock3KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock3KeysPart0 p hp


theorem case5SourceBlock4Enum :
    case5RangeCheck case5RowBlockCheck 4 1 = true :=
  case5BoundedRows_check 4 (by decide +kernel)

private theorem case5SourceBlock4RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry11.2))) && (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry91.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart0Item0 : case5RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock4KeysPart0Item0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock4RowsPart0Item1 : case5RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock4KeysPart0Item1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock4RowsPart0Item2 : case5RowOk ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock4KeysPart0Item2 : decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock4RowsPart0Item3 : case5RowOk ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock4KeysPart0Item3 : decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock4RowsPart0 : case5RowsForBlock4Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part0, List.all_cons, List.all_nil, case5SourceBlock4RowsPart0Item0, case5SourceBlock4RowsPart0Item1, case5SourceBlock4RowsPart0Item2, case5SourceBlock4RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart0 :
    case5RowsForBlock4Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart0Item0 (case5BoolAndTrue case5SourceBlock4KeysPart0Item1 (case5BoolAndTrue case5SourceBlock4KeysPart0Item2 (case5BoolAndTrue case5SourceBlock4KeysPart0Item3 rfl))))

theorem case5SourceBlock4RowsPart1Item0 : case5RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock4KeysPart1Item0 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock4RowsPart1Item1 : case5RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock4KeysPart1Item1 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock4RowsPart1Item2 : case5RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart1Item2 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock4RowsPart1Item3 : case5RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart1Item3 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock4RowsPart1 : case5RowsForBlock4Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part1, List.all_cons, List.all_nil, case5SourceBlock4RowsPart1Item0, case5SourceBlock4RowsPart1Item1, case5SourceBlock4RowsPart1Item2, case5SourceBlock4RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart1 :
    case5RowsForBlock4Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart1Item0 (case5BoolAndTrue case5SourceBlock4KeysPart1Item1 (case5BoolAndTrue case5SourceBlock4KeysPart1Item2 (case5BoolAndTrue case5SourceBlock4KeysPart1Item3 rfl))))

private theorem case5SourceBlock4RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry108.2))) && (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry116.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart2Item0 : case5RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock4KeysPart2Item0 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock4RowsPart2Item1 : case5RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock4KeysPart2Item1 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock4RowsPart2Item2 : case5RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock4KeysPart2Item2 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock4RowsPart2Item3 : case5RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock4KeysPart2Item3 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock4RowsPart2 : case5RowsForBlock4Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part2, List.all_cons, List.all_nil, case5SourceBlock4RowsPart2Item0, case5SourceBlock4RowsPart2Item1, case5SourceBlock4RowsPart2Item2, case5SourceBlock4RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart2 :
    case5RowsForBlock4Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart2Item0 (case5BoolAndTrue case5SourceBlock4KeysPart2Item1 (case5BoolAndTrue case5SourceBlock4KeysPart2Item2 (case5BoolAndTrue case5SourceBlock4KeysPart2Item3 rfl))))

theorem case5SourceBlock4RowsPart3Item0 : case5RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock4KeysPart3Item0 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116 (by decide))

theorem case5SourceBlock4RowsPart3Item1 : case5RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock4KeysPart3Item1 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock4RowsPart3Item2 : case5RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart3Item2 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock4RowsPart3Item3 : case5RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart3Item3 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock4RowsPart3 : case5RowsForBlock4Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part3, List.all_cons, List.all_nil, case5SourceBlock4RowsPart3Item0, case5SourceBlock4RowsPart3Item1, case5SourceBlock4RowsPart3Item2, case5SourceBlock4RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart3 :
    case5RowsForBlock4Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart3Item0 (case5BoolAndTrue case5SourceBlock4KeysPart3Item1 (case5BoolAndTrue case5SourceBlock4KeysPart3Item2 (case5BoolAndTrue case5SourceBlock4KeysPart3Item3 rfl))))

private theorem case5SourceBlock4RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry103.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry109.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry117.2))) && (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry110.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart4Item0 : case5RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock4KeysPart4Item0 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock4RowsPart4Item1 : case5RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock4KeysPart4Item1 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock4RowsPart4Item2 : case5RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock4KeysPart4Item2 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock4RowsPart4Item3 : case5RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock4KeysPart4Item3 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117 (by decide))

theorem case5SourceBlock4RowsPart4 : case5RowsForBlock4Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part4, List.all_cons, List.all_nil, case5SourceBlock4RowsPart4Item0, case5SourceBlock4RowsPart4Item1, case5SourceBlock4RowsPart4Item2, case5SourceBlock4RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart4 :
    case5RowsForBlock4Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart4Item0 (case5BoolAndTrue case5SourceBlock4KeysPart4Item1 (case5BoolAndTrue case5SourceBlock4KeysPart4Item2 (case5BoolAndTrue case5SourceBlock4KeysPart4Item3 rfl))))

theorem case5SourceBlock4RowsPart5Item0 : case5RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock4KeysPart5Item0 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock4RowsPart5Item1 : case5RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock4KeysPart5Item1 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock4RowsPart5Item2 : case5RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart5Item2 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock4RowsPart5Item3 : case5RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart5Item3 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock4RowsPart5 : case5RowsForBlock4Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part5, List.all_cons, List.all_nil, case5SourceBlock4RowsPart5Item0, case5SourceBlock4RowsPart5Item1, case5SourceBlock4RowsPart5Item2, case5SourceBlock4RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart5 :
    case5RowsForBlock4Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart5Item0 (case5BoolAndTrue case5SourceBlock4KeysPart5Item1 (case5BoolAndTrue case5SourceBlock4KeysPart5Item2 (case5BoolAndTrue case5SourceBlock4KeysPart5Item3 rfl))))

private theorem case5SourceBlock4RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry118.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry105.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry111.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry119.2))) && (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry120.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry112.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry113.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry121.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart6Item0 : case5RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock4KeysPart6Item0 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118 (by decide))

theorem case5SourceBlock4RowsPart6Item1 : case5RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock4KeysPart6Item1 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock4RowsPart6Item2 : case5RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock4KeysPart6Item2 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock4RowsPart6Item3 : case5RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock4KeysPart6Item3 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119 (by decide))

theorem case5SourceBlock4RowsPart6 : case5RowsForBlock4Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part6, List.all_cons, List.all_nil, case5SourceBlock4RowsPart6Item0, case5SourceBlock4RowsPart6Item1, case5SourceBlock4RowsPart6Item2, case5SourceBlock4RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart6 :
    case5RowsForBlock4Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart6Item0 (case5BoolAndTrue case5SourceBlock4KeysPart6Item1 (case5BoolAndTrue case5SourceBlock4KeysPart6Item2 (case5BoolAndTrue case5SourceBlock4KeysPart6Item3 rfl))))

theorem case5SourceBlock4RowsPart7Item0 : case5RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock4KeysPart7Item0 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120 (by decide))

theorem case5SourceBlock4RowsPart7Item1 : case5RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock4KeysPart7Item1 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock4RowsPart7Item2 : case5RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart7Item2 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock4RowsPart7Item3 : case5RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart7Item3 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock4RowsPart7 : case5RowsForBlock4Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part7, List.all_cons, List.all_nil, case5SourceBlock4RowsPart7Item0, case5SourceBlock4RowsPart7Item1, case5SourceBlock4RowsPart7Item2, case5SourceBlock4RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart7 :
    case5RowsForBlock4Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart7Item0 (case5BoolAndTrue case5SourceBlock4KeysPart7Item1 (case5BoolAndTrue case5SourceBlock4KeysPart7Item2 (case5BoolAndTrue case5SourceBlock4KeysPart7Item3 rfl))))

private theorem case5SourceBlock4RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry122.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry123.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry124.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry97.2))) && (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry101.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry106.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry114.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry125.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart8Item0 : case5RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock4KeysPart8Item0 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock4RowsPart8Item1 : case5RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock4KeysPart8Item1 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock4RowsPart8Item2 : case5RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock4KeysPart8Item2 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock4RowsPart8Item3 : case5RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock4KeysPart8Item3 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock4RowsPart8 : case5RowsForBlock4Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part8, List.all_cons, List.all_nil, case5SourceBlock4RowsPart8Item0, case5SourceBlock4RowsPart8Item1, case5SourceBlock4RowsPart8Item2, case5SourceBlock4RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart8 :
    case5RowsForBlock4Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart8Item0 (case5BoolAndTrue case5SourceBlock4KeysPart8Item1 (case5BoolAndTrue case5SourceBlock4KeysPart8Item2 (case5BoolAndTrue case5SourceBlock4KeysPart8Item3 rfl))))

theorem case5SourceBlock4RowsPart9Item0 : case5RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock4KeysPart9Item0 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock4RowsPart9Item1 : case5RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock4KeysPart9Item1 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock4RowsPart9Item2 : case5RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart9Item2 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114 (by decide))

theorem case5SourceBlock4RowsPart9Item3 : case5RowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart9Item3 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125 (by decide))

theorem case5SourceBlock4RowsPart9 : case5RowsForBlock4Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part9, List.all_cons, List.all_nil, case5SourceBlock4RowsPart9Item0, case5SourceBlock4RowsPart9Item1, case5SourceBlock4RowsPart9Item2, case5SourceBlock4RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart9 :
    case5RowsForBlock4Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart9Item0 (case5BoolAndTrue case5SourceBlock4KeysPart9Item1 (case5BoolAndTrue case5SourceBlock4KeysPart9Item2 (case5BoolAndTrue case5SourceBlock4KeysPart9Item3 rfl))))

private theorem case5SourceBlock4RowsPart10Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry107.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry115.2)) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry126.2) && ((sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry127.2) && (sparseRow (case5LookupBlock case5BlockCache 4) case5BEntry128.2)))) = true := by decide +kernel

theorem case5SourceBlock4RowsPart10Item0 : case5RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart10Item0_batch).1).1)
theorem case5SourceBlock4KeysPart10Item0 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock4RowsPart10Item1 : case5RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart10Item0_batch).1).2)
theorem case5SourceBlock4KeysPart10Item1 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115 (by decide))

theorem case5SourceBlock4RowsPart10Item2 : case5RowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart10Item0_batch).2).1)
theorem case5SourceBlock4KeysPart10Item2 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126 (by decide))

theorem case5SourceBlock4RowsPart10Item3 : case5RowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock4KeysPart10Item3 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127 (by decide))

theorem case5SourceBlock4RowsPart10 : case5RowsForBlock4Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part10, List.all_cons, List.all_nil, case5SourceBlock4RowsPart10Item0, case5SourceBlock4RowsPart10Item1, case5SourceBlock4RowsPart10Item2, case5SourceBlock4RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock4KeysPart10 :
    case5RowsForBlock4Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart10Item0 (case5BoolAndTrue case5SourceBlock4KeysPart10Item1 (case5BoolAndTrue case5SourceBlock4KeysPart10Item2 (case5BoolAndTrue case5SourceBlock4KeysPart10Item3 rfl))))

theorem case5SourceBlock4RowsPart11Item0 : case5RowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry128 case5BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock4RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock4KeysPart11Item0 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry128 case5BEntryMem128 (by decide))

theorem case5SourceBlock4RowsPart11 : case5RowsForBlock4Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock4Part11, List.all_cons, List.all_nil, case5SourceBlock4RowsPart11Item0, Bool.true_and]

theorem case5SourceBlock4KeysPart11 :
    case5RowsForBlock4Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock4KeysPart11Item0 rfl)

theorem case5SourceBlock4Rows :
    case5RangeCheck case5ActualBlockRowsOK 4 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock4.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock4RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock4RowsPart0 p hp

theorem case5SourceBlock4Keys :
    case5RangeCheck case5ActualBlockKeysOK 4 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock4 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock4KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock4KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
