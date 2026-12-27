module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock24Enum :
    case7RangeCheck case7RowBlockCheck 24 1 = true :=
  case7BoundedRows_check 24 (by decide +kernel)

private theorem case7SourceBlock24RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry11.2)))) = true := by decide +kernel

theorem case7SourceBlock24RowsPart0Item0 : case7RowOk ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock24KeysPart0Item0 : decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock24RowsPart0Item1 : case7RowOk ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock24KeysPart0Item1 : decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock24RowsPart0Item2 : case7RowOk ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock24KeysPart0Item2 : decide (((24,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock24RowsPart0Item3 : case7RowOk ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock24KeysPart0Item3 : decide (((24,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock24RowsPart0 : case7RowsForBlock24Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part0, List.all_cons, List.all_nil, case7SourceBlock24RowsPart0Item0, case7SourceBlock24RowsPart0Item1, case7SourceBlock24RowsPart0Item2, case7SourceBlock24RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart0 :
    case7RowsForBlock24Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart0Item0 (case7BoolAndTrue case7SourceBlock24KeysPart0Item1 (case7BoolAndTrue case7SourceBlock24KeysPart0Item2 (case7BoolAndTrue case7SourceBlock24KeysPart0Item3 rfl))))

theorem case7SourceBlock24RowsPart1Item0 : case7RowOk ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock24KeysPart1Item0 : decide (((24,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock24RowsPart1Item1 : case7RowOk ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock24KeysPart1Item1 : decide (((24,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock24RowsPart1Item2 : case7RowOk ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock24KeysPart1Item2 : decide (((24,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock24RowsPart1Item3 : case7RowOk ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock24KeysPart1Item3 : decide (((24,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock24RowsPart1 : case7RowsForBlock24Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part1, List.all_cons, List.all_nil, case7SourceBlock24RowsPart1Item0, case7SourceBlock24RowsPart1Item1, case7SourceBlock24RowsPart1Item2, case7SourceBlock24RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart1 :
    case7RowsForBlock24Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart1Item0 (case7BoolAndTrue case7SourceBlock24KeysPart1Item1 (case7BoolAndTrue case7SourceBlock24KeysPart1Item2 (case7BoolAndTrue case7SourceBlock24KeysPart1Item3 rfl))))

private theorem case7SourceBlock24RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry13.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry14.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry15.2))) && (((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry21.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry27.2)))) = true := by decide +kernel

theorem case7SourceBlock24RowsPart2Item0 : case7RowOk ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock24KeysPart2Item0 : decide (((24,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock24RowsPart2Item1 : case7RowOk ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock24KeysPart2Item1 : decide (((24,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock24RowsPart2Item2 : case7RowOk ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock24KeysPart2Item2 : decide (((24,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock24RowsPart2Item3 : case7RowOk ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock24KeysPart2Item3 : decide (((24,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock24RowsPart2 : case7RowsForBlock24Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part2, List.all_cons, List.all_nil, case7SourceBlock24RowsPart2Item0, case7SourceBlock24RowsPart2Item1, case7SourceBlock24RowsPart2Item2, case7SourceBlock24RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart2 :
    case7RowsForBlock24Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart2Item0 (case7BoolAndTrue case7SourceBlock24KeysPart2Item1 (case7BoolAndTrue case7SourceBlock24KeysPart2Item2 (case7BoolAndTrue case7SourceBlock24KeysPart2Item3 rfl))))

theorem case7SourceBlock24RowsPart3Item0 : case7RowOk ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock24KeysPart3Item0 : decide (((24,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock24RowsPart3Item1 : case7RowOk ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock24KeysPart3Item1 : decide (((24,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock24RowsPart3Item2 : case7RowOk ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock24KeysPart3Item2 : decide (((24,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock24RowsPart3Item3 : case7RowOk ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock24KeysPart3Item3 : decide (((24,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock24RowsPart3 : case7RowsForBlock24Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part3, List.all_cons, List.all_nil, case7SourceBlock24RowsPart3Item0, case7SourceBlock24RowsPart3Item1, case7SourceBlock24RowsPart3Item2, case7SourceBlock24RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart3 :
    case7RowsForBlock24Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart3Item0 (case7BoolAndTrue case7SourceBlock24KeysPart3Item1 (case7BoolAndTrue case7SourceBlock24KeysPart3Item2 (case7BoolAndTrue case7SourceBlock24KeysPart3Item3 rfl))))

private theorem case7SourceBlock24RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry37.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry38.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry43.2))) && (((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 24) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock24RowsPart4Item0 : case7RowOk ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock24KeysPart4Item0 : decide (((24,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock24RowsPart4Item1 : case7RowOk ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock24KeysPart4Item1 : decide (((24,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock24RowsPart4Item2 : case7RowOk ((24,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock24KeysPart4Item2 : decide (((24,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock24RowsPart4Item3 : case7RowOk ((24,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock24KeysPart4Item3 : decide (((24,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock24RowsPart4 : case7RowsForBlock24Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part4, List.all_cons, List.all_nil, case7SourceBlock24RowsPart4Item0, case7SourceBlock24RowsPart4Item1, case7SourceBlock24RowsPart4Item2, case7SourceBlock24RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart4 :
    case7RowsForBlock24Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart4Item0 (case7BoolAndTrue case7SourceBlock24KeysPart4Item1 (case7BoolAndTrue case7SourceBlock24KeysPart4Item2 (case7BoolAndTrue case7SourceBlock24KeysPart4Item3 rfl))))

theorem case7SourceBlock24RowsPart5Item0 : case7RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock24KeysPart5Item0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock24RowsPart5Item1 : case7RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock24KeysPart5Item1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock24RowsPart5Item2 : case7RowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock24KeysPart5Item2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock24RowsPart5Item3 : case7RowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock24RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock24KeysPart5Item3 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock24RowsPart5 : case7RowsForBlock24Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock24Part5, List.all_cons, List.all_nil, case7SourceBlock24RowsPart5Item0, case7SourceBlock24RowsPart5Item1, case7SourceBlock24RowsPart5Item2, case7SourceBlock24RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock24KeysPart5 :
    case7RowsForBlock24Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock24KeysPart5Item0 (case7BoolAndTrue case7SourceBlock24KeysPart5Item1 (case7BoolAndTrue case7SourceBlock24KeysPart5Item2 (case7BoolAndTrue case7SourceBlock24KeysPart5Item3 rfl))))

theorem case7SourceBlock24Rows :
    case7RangeCheck case7ActualBlockRowsOK 24 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock24.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock24RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock24RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock24RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock24RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock24RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock24RowsPart0 p hp

theorem case7SourceBlock24Keys :
    case7RangeCheck case7ActualBlockKeysOK 24 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock24.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock24KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock24KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock24KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock24KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock24KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock24KeysPart0 p hp


theorem case7SourceBlock25Enum :
    case7RangeCheck case7RowBlockCheck 25 1 = true :=
  case7BoundedRows_check 25 (by decide +kernel)

private theorem case7SourceBlock25RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry11.2)) && ((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry13.2)))) = true := by decide +kernel

theorem case7SourceBlock25RowsPart0Item0 : case7RowOk ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock25KeysPart0Item0 : decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock25RowsPart0Item1 : case7RowOk ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock25KeysPart0Item1 : decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock25RowsPart0Item2 : case7RowOk ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock25KeysPart0Item2 : decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock25RowsPart0Item3 : case7RowOk ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock25KeysPart0Item3 : decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock25RowsPart0 : case7RowsForBlock25Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock25Part0, List.all_cons, List.all_nil, case7SourceBlock25RowsPart0Item0, case7SourceBlock25RowsPart0Item1, case7SourceBlock25RowsPart0Item2, case7SourceBlock25RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock25KeysPart0 :
    case7RowsForBlock25Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock25KeysPart0Item0 (case7BoolAndTrue case7SourceBlock25KeysPart0Item1 (case7BoolAndTrue case7SourceBlock25KeysPart0Item2 (case7BoolAndTrue case7SourceBlock25KeysPart0Item3 rfl))))

theorem case7SourceBlock25RowsPart1Item0 : case7RowOk ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock25KeysPart1Item0 : decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock25RowsPart1Item1 : case7RowOk ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock25KeysPart1Item1 : decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock25RowsPart1Item2 : case7RowOk ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock25KeysPart1Item2 : decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock25RowsPart1Item3 : case7RowOk ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock25KeysPart1Item3 : decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock25RowsPart1 : case7RowsForBlock25Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock25Part1, List.all_cons, List.all_nil, case7SourceBlock25RowsPart1Item0, case7SourceBlock25RowsPart1Item1, case7SourceBlock25RowsPart1Item2, case7SourceBlock25RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock25KeysPart1 :
    case7RowsForBlock25Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock25KeysPart1Item0 (case7BoolAndTrue case7SourceBlock25KeysPart1Item1 (case7BoolAndTrue case7SourceBlock25KeysPart1Item2 (case7BoolAndTrue case7SourceBlock25KeysPart1Item3 rfl))))

private theorem case7SourceBlock25RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry20.2) && ((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry66.2))) && (((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry68.2)) && ((sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 25) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock25RowsPart2Item0 : case7RowOk ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).1).1)
theorem case7SourceBlock25KeysPart2Item0 : decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock25RowsPart2Item1 : case7RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock25KeysPart2Item1 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock25RowsPart2Item2 : case7RowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock25KeysPart2Item2 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock25RowsPart2Item3 : case7RowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock25KeysPart2Item3 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock25RowsPart2 : case7RowsForBlock25Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock25Part2, List.all_cons, List.all_nil, case7SourceBlock25RowsPart2Item0, case7SourceBlock25RowsPart2Item1, case7SourceBlock25RowsPart2Item2, case7SourceBlock25RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock25KeysPart2 :
    case7RowsForBlock25Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock25KeysPart2Item0 (case7BoolAndTrue case7SourceBlock25KeysPart2Item1 (case7BoolAndTrue case7SourceBlock25KeysPart2Item2 (case7BoolAndTrue case7SourceBlock25KeysPart2Item3 rfl))))

theorem case7SourceBlock25RowsPart3Item0 : case7RowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock25KeysPart3Item0 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock25RowsPart3Item1 : case7RowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock25KeysPart3Item1 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock25RowsPart3Item2 : case7RowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock25RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock25KeysPart3Item2 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock25RowsPart3 : case7RowsForBlock25Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock25Part3, List.all_cons, List.all_nil, case7SourceBlock25RowsPart3Item0, case7SourceBlock25RowsPart3Item1, case7SourceBlock25RowsPart3Item2, Bool.true_and]

theorem case7SourceBlock25KeysPart3 :
    case7RowsForBlock25Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock25KeysPart3Item0 (case7BoolAndTrue case7SourceBlock25KeysPart3Item1 (case7BoolAndTrue case7SourceBlock25KeysPart3Item2 rfl)))

theorem case7SourceBlock25Rows :
    case7RangeCheck case7ActualBlockRowsOK 25 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock25.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock25RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock25RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock25RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock25RowsPart0 p hp

theorem case7SourceBlock25Keys :
    case7RangeCheck case7ActualBlockKeysOK 25 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock25.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock25KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock25KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock25KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock25KeysPart0 p hp


theorem case7SourceBlock26Enum :
    case7RangeCheck case7RowBlockCheck 26 1 = true :=
  case7BoundedRows_check 26 (by decide +kernel)

private theorem case7SourceBlock26RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry11.2))) && (((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock26RowsPart0Item0 : case7RowOk ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock26KeysPart0Item0 : decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock26RowsPart0Item1 : case7RowOk ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock26KeysPart0Item1 : decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock26RowsPart0Item2 : case7RowOk ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock26KeysPart0Item2 : decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock26RowsPart0Item3 : case7RowOk ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock26KeysPart0Item3 : decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock26RowsPart0 : case7RowsForBlock26Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock26Part0, List.all_cons, List.all_nil, case7SourceBlock26RowsPart0Item0, case7SourceBlock26RowsPart0Item1, case7SourceBlock26RowsPart0Item2, case7SourceBlock26RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock26KeysPart0 :
    case7RowsForBlock26Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock26KeysPart0Item0 (case7BoolAndTrue case7SourceBlock26KeysPart0Item1 (case7BoolAndTrue case7SourceBlock26KeysPart0Item2 (case7BoolAndTrue case7SourceBlock26KeysPart0Item3 rfl))))

theorem case7SourceBlock26RowsPart1Item0 : case7RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock26KeysPart1Item0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock26RowsPart1Item1 : case7RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock26KeysPart1Item1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock26RowsPart1Item2 : case7RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock26KeysPart1Item2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock26RowsPart1Item3 : case7RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock26KeysPart1Item3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock26RowsPart1 : case7RowsForBlock26Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock26Part1, List.all_cons, List.all_nil, case7SourceBlock26RowsPart1Item0, case7SourceBlock26RowsPart1Item1, case7SourceBlock26RowsPart1Item2, case7SourceBlock26RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock26KeysPart1 :
    case7RowsForBlock26Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock26KeysPart1Item0 (case7BoolAndTrue case7SourceBlock26KeysPart1Item1 (case7BoolAndTrue case7SourceBlock26KeysPart1Item2 (case7BoolAndTrue case7SourceBlock26KeysPart1Item3 rfl))))

private theorem case7SourceBlock26RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry73.2) && ((sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 26) case7BEntry77.2)))) = true := by decide +kernel

theorem case7SourceBlock26RowsPart2Item0 : case7RowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart2Item0_batch).1).1)
theorem case7SourceBlock26KeysPart2Item0 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock26RowsPart2Item1 : case7RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart2Item0_batch).1).2)
theorem case7SourceBlock26KeysPart2Item1 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock26RowsPart2Item2 : case7RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart2Item0_batch).2).1)
theorem case7SourceBlock26KeysPart2Item2 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock26RowsPart2Item3 : case7RowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock26KeysPart2Item3 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock26RowsPart2 : case7RowsForBlock26Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock26Part2, List.all_cons, List.all_nil, case7SourceBlock26RowsPart2Item0, case7SourceBlock26RowsPart2Item1, case7SourceBlock26RowsPart2Item2, case7SourceBlock26RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock26KeysPart2 :
    case7RowsForBlock26Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock26KeysPart2Item0 (case7BoolAndTrue case7SourceBlock26KeysPart2Item1 (case7BoolAndTrue case7SourceBlock26KeysPart2Item2 (case7BoolAndTrue case7SourceBlock26KeysPart2Item3 rfl))))

theorem case7SourceBlock26RowsPart3Item0 : case7RowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock26RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock26KeysPart3Item0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock26RowsPart3 : case7RowsForBlock26Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock26Part3, List.all_cons, List.all_nil, case7SourceBlock26RowsPart3Item0, Bool.true_and]

theorem case7SourceBlock26KeysPart3 :
    case7RowsForBlock26Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock26KeysPart3Item0 rfl)

theorem case7SourceBlock26Rows :
    case7RangeCheck case7ActualBlockRowsOK 26 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock26.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock26RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock26RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock26RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock26RowsPart0 p hp

theorem case7SourceBlock26Keys :
    case7RangeCheck case7ActualBlockKeysOK 26 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock26.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock26KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock26KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock26KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock26KeysPart0 p hp


theorem case7SourceBlock27Enum :
    case7RangeCheck case7RowBlockCheck 27 1 = true :=
  case7BoundedRows_check 27 (by decide +kernel)

private theorem case7SourceBlock27RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock27RowsPart0Item0 : case7RowOk ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock27KeysPart0Item0 : decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock27RowsPart0Item1 : case7RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock27KeysPart0Item1 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock27RowsPart0Item2 : case7RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock27KeysPart0Item2 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock27RowsPart0Item3 : case7RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock27KeysPart0Item3 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock27RowsPart0 : case7RowsForBlock27Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock27Part0, List.all_cons, List.all_nil, case7SourceBlock27RowsPart0Item0, case7SourceBlock27RowsPart0Item1, case7SourceBlock27RowsPart0Item2, case7SourceBlock27RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock27KeysPart0 :
    case7RowsForBlock27Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock27KeysPart0Item0 (case7BoolAndTrue case7SourceBlock27KeysPart0Item1 (case7BoolAndTrue case7SourceBlock27KeysPart0Item2 (case7BoolAndTrue case7SourceBlock27KeysPart0Item3 rfl))))

theorem case7SourceBlock27RowsPart1Item0 : case7RowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock27KeysPart1Item0 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock27RowsPart1Item1 : case7RowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock27KeysPart1Item1 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock27RowsPart1Item2 : case7RowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock27KeysPart1Item2 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock27RowsPart1Item3 : case7RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock27KeysPart1Item3 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock27RowsPart1 : case7RowsForBlock27Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock27Part1, List.all_cons, List.all_nil, case7SourceBlock27RowsPart1Item0, case7SourceBlock27RowsPart1Item1, case7SourceBlock27RowsPart1Item2, case7SourceBlock27RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock27KeysPart1 :
    case7RowsForBlock27Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock27KeysPart1Item0 (case7BoolAndTrue case7SourceBlock27KeysPart1Item1 (case7BoolAndTrue case7SourceBlock27KeysPart1Item2 (case7BoolAndTrue case7SourceBlock27KeysPart1Item3 rfl))))

private theorem case7SourceBlock27RowsPart2Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry73.2) && ((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry75.2))) && ((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry77.2) && ((sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry78.2) && (sparseRow (case7LookupBlock case7BlockCache 27) case7BEntry86.2)))) = true := by decide +kernel

theorem case7SourceBlock27RowsPart2Item0 : case7RowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).1).1)
theorem case7SourceBlock27KeysPart2Item0 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock27RowsPart2Item1 : case7RowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock27KeysPart2Item1 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock27RowsPart2Item2 : case7RowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock27KeysPart2Item2 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock27RowsPart2Item3 : case7RowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).2).1)
theorem case7SourceBlock27KeysPart2Item3 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock27RowsPart2 : case7RowsForBlock27Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock27Part2, List.all_cons, List.all_nil, case7SourceBlock27RowsPart2Item0, case7SourceBlock27RowsPart2Item1, case7SourceBlock27RowsPart2Item2, case7SourceBlock27RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock27KeysPart2 :
    case7RowsForBlock27Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock27KeysPart2Item0 (case7BoolAndTrue case7SourceBlock27KeysPart2Item1 (case7BoolAndTrue case7SourceBlock27KeysPart2Item2 (case7BoolAndTrue case7SourceBlock27KeysPart2Item3 rfl))))

theorem case7SourceBlock27RowsPart3Item0 : case7RowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock27KeysPart3Item0 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock27RowsPart3Item1 : case7RowOk ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock27RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock27KeysPart3Item1 : decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock27RowsPart3 : case7RowsForBlock27Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock27Part3, List.all_cons, List.all_nil, case7SourceBlock27RowsPart3Item0, case7SourceBlock27RowsPart3Item1, Bool.true_and]

theorem case7SourceBlock27KeysPart3 :
    case7RowsForBlock27Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock27KeysPart3Item0 (case7BoolAndTrue case7SourceBlock27KeysPart3Item1 rfl))

theorem case7SourceBlock27Rows :
    case7RangeCheck case7ActualBlockRowsOK 27 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock27.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock27RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock27RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock27RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock27RowsPart0 p hp

theorem case7SourceBlock27Keys :
    case7RangeCheck case7ActualBlockKeysOK 27 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock27.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock27KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock27KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock27KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock27KeysPart0 p hp


theorem case7SourceBlock28Enum :
    case7RangeCheck case7RowBlockCheck 28 1 = true :=
  case7BoundedRows_check 28 (by decide +kernel)

private theorem case7SourceBlock28RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry71.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock28RowsPart0Item0 : case7RowOk ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock28KeysPart0Item0 : decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock28RowsPart0Item1 : case7RowOk ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock28KeysPart0Item1 : decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock28RowsPart0Item2 : case7RowOk ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock28KeysPart0Item2 : decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock28RowsPart0Item3 : case7RowOk ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock28KeysPart0Item3 : decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock28RowsPart0 : case7RowsForBlock28Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock28Part0, List.all_cons, List.all_nil, case7SourceBlock28RowsPart0Item0, case7SourceBlock28RowsPart0Item1, case7SourceBlock28RowsPart0Item2, case7SourceBlock28RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock28KeysPart0 :
    case7RowsForBlock28Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock28KeysPart0Item0 (case7BoolAndTrue case7SourceBlock28KeysPart0Item1 (case7BoolAndTrue case7SourceBlock28KeysPart0Item2 (case7BoolAndTrue case7SourceBlock28KeysPart0Item3 rfl))))

theorem case7SourceBlock28RowsPart1Item0 : case7RowOk ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock28KeysPart1Item0 : decide (((28,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock28RowsPart1Item1 : case7RowOk ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock28KeysPart1Item1 : decide (((28,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock28RowsPart1Item2 : case7RowOk ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock28KeysPart1Item2 : decide (((28,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock28RowsPart1Item3 : case7RowOk ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock28KeysPart1Item3 : decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock28RowsPart1 : case7RowsForBlock28Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock28Part1, List.all_cons, List.all_nil, case7SourceBlock28RowsPart1Item0, case7SourceBlock28RowsPart1Item1, case7SourceBlock28RowsPart1Item2, case7SourceBlock28RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock28KeysPart1 :
    case7RowsForBlock28Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock28KeysPart1Item0 (case7BoolAndTrue case7SourceBlock28KeysPart1Item1 (case7BoolAndTrue case7SourceBlock28KeysPart1Item2 (case7BoolAndTrue case7SourceBlock28KeysPart1Item3 rfl))))

private theorem case7SourceBlock28RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry76.2))) && (((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry80.2)))) = true := by decide +kernel

theorem case7SourceBlock28RowsPart2Item0 : case7RowOk ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock28KeysPart2Item0 : decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock28RowsPart2Item1 : case7RowOk ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock28KeysPart2Item1 : decide (((28,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock28RowsPart2Item2 : case7RowOk ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock28KeysPart2Item2 : decide (((28,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock28RowsPart2Item3 : case7RowOk ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock28KeysPart2Item3 : decide (((28,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock28RowsPart2 : case7RowsForBlock28Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock28Part2, List.all_cons, List.all_nil, case7SourceBlock28RowsPart2Item0, case7SourceBlock28RowsPart2Item1, case7SourceBlock28RowsPart2Item2, case7SourceBlock28RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock28KeysPart2 :
    case7RowsForBlock28Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock28KeysPart2Item0 (case7BoolAndTrue case7SourceBlock28KeysPart2Item1 (case7BoolAndTrue case7SourceBlock28KeysPart2Item2 (case7BoolAndTrue case7SourceBlock28KeysPart2Item3 rfl))))

theorem case7SourceBlock28RowsPart3Item0 : case7RowOk ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock28KeysPart3Item0 : decide (((28,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock28RowsPart3Item1 : case7RowOk ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock28KeysPart3Item1 : decide (((28,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock28RowsPart3Item2 : case7RowOk ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock28KeysPart3Item2 : decide (((28,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock28RowsPart3Item3 : case7RowOk ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock28KeysPart3Item3 : decide (((28,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock28RowsPart3 : case7RowsForBlock28Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock28Part3, List.all_cons, List.all_nil, case7SourceBlock28RowsPart3Item0, case7SourceBlock28RowsPart3Item1, case7SourceBlock28RowsPart3Item2, case7SourceBlock28RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock28KeysPart3 :
    case7RowsForBlock28Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock28KeysPart3Item0 (case7BoolAndTrue case7SourceBlock28KeysPart3Item1 (case7BoolAndTrue case7SourceBlock28KeysPart3Item2 (case7BoolAndTrue case7SourceBlock28KeysPart3Item3 rfl))))

private theorem case7SourceBlock28RowsPart4Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry86.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry93.2)) && ((sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry94.2) && (sparseRow (case7LookupBlock case7BlockCache 28) case7BEntry95.2))) = true := by decide +kernel

theorem case7SourceBlock28RowsPart4Item0 : case7RowOk ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart4Item0_batch).1).1)
theorem case7SourceBlock28KeysPart4Item0 : decide (((28,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock28RowsPart4Item1 : case7RowOk ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart4Item0_batch).1).2)
theorem case7SourceBlock28KeysPart4Item1 : decide (((28,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry93 case7BEntryMem93 (by decide))

theorem case7SourceBlock28RowsPart4Item2 : case7RowOk ((28,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart4Item0_batch).2).1)
theorem case7SourceBlock28KeysPart4Item2 : decide (((28,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry94 case7BEntryMem94 (by decide))

theorem case7SourceBlock28RowsPart4Item3 : case7RowOk ((28,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((28,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock28RowsPart4Item0_batch).2).2)
theorem case7SourceBlock28KeysPart4Item3 : decide (((28,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((28,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry95 case7BEntryMem95 (by decide))

theorem case7SourceBlock28RowsPart4 : case7RowsForBlock28Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock28Part4, List.all_cons, List.all_nil, case7SourceBlock28RowsPart4Item0, case7SourceBlock28RowsPart4Item1, case7SourceBlock28RowsPart4Item2, case7SourceBlock28RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock28KeysPart4 :
    case7RowsForBlock28Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((28,⟨1,1,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock28KeysPart4Item0 (case7BoolAndTrue case7SourceBlock28KeysPart4Item1 (case7BoolAndTrue case7SourceBlock28KeysPart4Item2 (case7BoolAndTrue case7SourceBlock28KeysPart4Item3 rfl))))

theorem case7SourceBlock28Rows :
    case7RangeCheck case7ActualBlockRowsOK 28 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock28.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock28RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock28RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock28RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock28RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock28RowsPart0 p hp

theorem case7SourceBlock28Keys :
    case7RangeCheck case7ActualBlockKeysOK 28 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock28.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock28KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock28KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock28KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock28KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock28KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
