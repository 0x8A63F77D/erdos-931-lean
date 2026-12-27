module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock13Enum :
    case4RangeCheck case4RowBlockCheck 13 1 = true :=
  case4BoundedRows_check 13 (by decide +kernel)

private theorem case4SourceBlock13RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry11.2)))) = true := by decide +kernel

theorem case4SourceBlock13RowsPart0Item0 : case4RowOk ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock13KeysPart0Item0 : decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock13RowsPart0Item1 : case4RowOk ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock13KeysPart0Item1 : decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock13RowsPart0Item2 : case4RowOk ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock13KeysPart0Item2 : decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock13RowsPart0Item3 : case4RowOk ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock13KeysPart0Item3 : decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock13RowsPart0 : case4RowsForBlock13Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part0, List.all_cons, List.all_nil, case4SourceBlock13RowsPart0Item0, case4SourceBlock13RowsPart0Item1, case4SourceBlock13RowsPart0Item2, case4SourceBlock13RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart0 :
    case4RowsForBlock13Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart0Item0 (case4BoolAndTrue case4SourceBlock13KeysPart0Item1 (case4BoolAndTrue case4SourceBlock13KeysPart0Item2 (case4BoolAndTrue case4SourceBlock13KeysPart0Item3 rfl))))

theorem case4SourceBlock13RowsPart1Item0 : case4RowOk ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock13KeysPart1Item0 : decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock13RowsPart1Item1 : case4RowOk ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock13KeysPart1Item1 : decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock13RowsPart1Item2 : case4RowOk ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock13KeysPart1Item2 : decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock13RowsPart1Item3 : case4RowOk ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock13KeysPart1Item3 : decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock13RowsPart1 : case4RowsForBlock13Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part1, List.all_cons, List.all_nil, case4SourceBlock13RowsPart1Item0, case4SourceBlock13RowsPart1Item1, case4SourceBlock13RowsPart1Item2, case4SourceBlock13RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart1 :
    case4RowsForBlock13Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart1Item0 (case4BoolAndTrue case4SourceBlock13KeysPart1Item1 (case4BoolAndTrue case4SourceBlock13KeysPart1Item2 (case4BoolAndTrue case4SourceBlock13KeysPart1Item3 rfl))))

private theorem case4SourceBlock13RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry13.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry15.2))) && (((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry21.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry27.2)))) = true := by decide +kernel

theorem case4SourceBlock13RowsPart2Item0 : case4RowOk ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock13KeysPart2Item0 : decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock13RowsPart2Item1 : case4RowOk ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock13KeysPart2Item1 : decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock13RowsPart2Item2 : case4RowOk ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock13KeysPart2Item2 : decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock13RowsPart2Item3 : case4RowOk ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock13KeysPart2Item3 : decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock13RowsPart2 : case4RowsForBlock13Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part2, List.all_cons, List.all_nil, case4SourceBlock13RowsPart2Item0, case4SourceBlock13RowsPart2Item1, case4SourceBlock13RowsPart2Item2, case4SourceBlock13RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart2 :
    case4RowsForBlock13Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart2Item0 (case4BoolAndTrue case4SourceBlock13KeysPart2Item1 (case4BoolAndTrue case4SourceBlock13KeysPart2Item2 (case4BoolAndTrue case4SourceBlock13KeysPart2Item3 rfl))))

theorem case4SourceBlock13RowsPart3Item0 : case4RowOk ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock13KeysPart3Item0 : decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock13RowsPart3Item1 : case4RowOk ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock13KeysPart3Item1 : decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock13RowsPart3Item2 : case4RowOk ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock13KeysPart3Item2 : decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock13RowsPart3Item3 : case4RowOk ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock13KeysPart3Item3 : decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock13RowsPart3 : case4RowsForBlock13Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part3, List.all_cons, List.all_nil, case4SourceBlock13RowsPart3Item0, case4SourceBlock13RowsPart3Item1, case4SourceBlock13RowsPart3Item2, case4SourceBlock13RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart3 :
    case4RowsForBlock13Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart3Item0 (case4BoolAndTrue case4SourceBlock13KeysPart3Item1 (case4BoolAndTrue case4SourceBlock13KeysPart3Item2 (case4BoolAndTrue case4SourceBlock13KeysPart3Item3 rfl))))

private theorem case4SourceBlock13RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock13RowsPart4Item0 : case4RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock13KeysPart4Item0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock13RowsPart4Item1 : case4RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock13KeysPart4Item1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock13RowsPart4Item2 : case4RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock13KeysPart4Item2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock13RowsPart4Item3 : case4RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock13KeysPart4Item3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock13RowsPart4 : case4RowsForBlock13Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part4, List.all_cons, List.all_nil, case4SourceBlock13RowsPart4Item0, case4SourceBlock13RowsPart4Item1, case4SourceBlock13RowsPart4Item2, case4SourceBlock13RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart4 :
    case4RowsForBlock13Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart4Item0 (case4BoolAndTrue case4SourceBlock13KeysPart4Item1 (case4BoolAndTrue case4SourceBlock13KeysPart4Item2 (case4BoolAndTrue case4SourceBlock13KeysPart4Item3 rfl))))

theorem case4SourceBlock13RowsPart5Item0 : case4RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock13KeysPart5Item0 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock13RowsPart5Item1 : case4RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock13KeysPart5Item1 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock13RowsPart5Item2 : case4RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock13KeysPart5Item2 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock13RowsPart5Item3 : case4RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock13KeysPart5Item3 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock13RowsPart5 : case4RowsForBlock13Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part5, List.all_cons, List.all_nil, case4SourceBlock13RowsPart5Item0, case4SourceBlock13RowsPart5Item1, case4SourceBlock13RowsPart5Item2, case4SourceBlock13RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart5 :
    case4RowsForBlock13Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart5Item0 (case4BoolAndTrue case4SourceBlock13KeysPart5Item1 (case4BoolAndTrue case4SourceBlock13KeysPart5Item2 (case4BoolAndTrue case4SourceBlock13KeysPart5Item3 rfl))))

private theorem case4SourceBlock13RowsPart6Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry72.2)) && ((sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 13) case4BEntry75.2))) = true := by decide +kernel

theorem case4SourceBlock13RowsPart6Item0 : case4RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart6Item0_batch).1).1)
theorem case4SourceBlock13KeysPart6Item0 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock13RowsPart6Item1 : case4RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart6Item0_batch).1).2)
theorem case4SourceBlock13KeysPart6Item1 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock13RowsPart6Item2 : case4RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart6Item0_batch).2).1)
theorem case4SourceBlock13KeysPart6Item2 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock13RowsPart6Item3 : case4RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock13RowsPart6Item0_batch).2).2)
theorem case4SourceBlock13KeysPart6Item3 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock13RowsPart6 : case4RowsForBlock13Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock13Part6, List.all_cons, List.all_nil, case4SourceBlock13RowsPart6Item0, case4SourceBlock13RowsPart6Item1, case4SourceBlock13RowsPart6Item2, case4SourceBlock13RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock13KeysPart6 :
    case4RowsForBlock13Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock13KeysPart6Item0 (case4BoolAndTrue case4SourceBlock13KeysPart6Item1 (case4BoolAndTrue case4SourceBlock13KeysPart6Item2 (case4BoolAndTrue case4SourceBlock13KeysPart6Item3 rfl))))

theorem case4SourceBlock13Rows :
    case4RangeCheck case4ActualBlockRowsOK 13 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock13.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock13RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock13RowsPart0 p hp

theorem case4SourceBlock13Keys :
    case4RangeCheck case4ActualBlockKeysOK 13 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock13KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock13KeysPart0 p hp


theorem case4SourceBlock14Enum :
    case4RangeCheck case4RowBlockCheck 14 1 = true :=
  case4BoundedRows_check 14 (by decide +kernel)

private theorem case4SourceBlock14RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry13.2)))) = true := by decide +kernel

theorem case4SourceBlock14RowsPart0Item0 : case4RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock14KeysPart0Item0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock14RowsPart0Item1 : case4RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock14KeysPart0Item1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock14RowsPart0Item2 : case4RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock14KeysPart0Item2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock14RowsPart0Item3 : case4RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock14KeysPart0Item3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock14RowsPart0 : case4RowsForBlock14Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part0, List.all_cons, List.all_nil, case4SourceBlock14RowsPart0Item0, case4SourceBlock14RowsPart0Item1, case4SourceBlock14RowsPart0Item2, case4SourceBlock14RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart0 :
    case4RowsForBlock14Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart0Item0 (case4BoolAndTrue case4SourceBlock14KeysPart0Item1 (case4BoolAndTrue case4SourceBlock14KeysPart0Item2 (case4BoolAndTrue case4SourceBlock14KeysPart0Item3 rfl))))

theorem case4SourceBlock14RowsPart1Item0 : case4RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock14KeysPart1Item0 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock14RowsPart1Item1 : case4RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock14KeysPart1Item1 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock14RowsPart1Item2 : case4RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock14KeysPart1Item2 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock14RowsPart1Item3 : case4RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock14KeysPart1Item3 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock14RowsPart1 : case4RowsForBlock14Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part1, List.all_cons, List.all_nil, case4SourceBlock14RowsPart1Item0, case4SourceBlock14RowsPart1Item1, case4SourceBlock14RowsPart1Item2, case4SourceBlock14RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart1 :
    case4RowsForBlock14Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart1Item0 (case4BoolAndTrue case4SourceBlock14KeysPart1Item1 (case4BoolAndTrue case4SourceBlock14KeysPart1Item2 (case4BoolAndTrue case4SourceBlock14KeysPart1Item3 rfl))))

private theorem case4SourceBlock14RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry68.2)))) = true := by decide +kernel

theorem case4SourceBlock14RowsPart2Item0 : case4RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock14KeysPart2Item0 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock14RowsPart2Item1 : case4RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock14KeysPart2Item1 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock14RowsPart2Item2 : case4RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock14KeysPart2Item2 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock14RowsPart2Item3 : case4RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock14KeysPart2Item3 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock14RowsPart2 : case4RowsForBlock14Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part2, List.all_cons, List.all_nil, case4SourceBlock14RowsPart2Item0, case4SourceBlock14RowsPart2Item1, case4SourceBlock14RowsPart2Item2, case4SourceBlock14RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart2 :
    case4RowsForBlock14Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart2Item0 (case4BoolAndTrue case4SourceBlock14KeysPart2Item1 (case4BoolAndTrue case4SourceBlock14KeysPart2Item2 (case4BoolAndTrue case4SourceBlock14KeysPart2Item3 rfl))))

theorem case4SourceBlock14RowsPart3Item0 : case4RowOk ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock14KeysPart3Item0 : decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock14RowsPart3Item1 : case4RowOk ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock14KeysPart3Item1 : decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock14RowsPart3Item2 : case4RowOk ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock14KeysPart3Item2 : decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock14RowsPart3Item3 : case4RowOk ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock14KeysPart3Item3 : decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock14RowsPart3 : case4RowsForBlock14Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part3, List.all_cons, List.all_nil, case4SourceBlock14RowsPart3Item0, case4SourceBlock14RowsPart3Item1, case4SourceBlock14RowsPart3Item2, case4SourceBlock14RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart3 :
    case4RowsForBlock14Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart3Item0 (case4BoolAndTrue case4SourceBlock14KeysPart3Item1 (case4BoolAndTrue case4SourceBlock14KeysPart3Item2 (case4BoolAndTrue case4SourceBlock14KeysPart3Item3 rfl))))

private theorem case4SourceBlock14RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry72.2))) && (((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry74.2)) && ((sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry76.2)))) = true := by decide +kernel

theorem case4SourceBlock14RowsPart4Item0 : case4RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock14KeysPart4Item0 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock14RowsPart4Item1 : case4RowOk ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock14KeysPart4Item1 : decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock14RowsPart4Item2 : case4RowOk ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock14KeysPart4Item2 : decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock14RowsPart4Item3 : case4RowOk ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock14KeysPart4Item3 : decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock14RowsPart4 : case4RowsForBlock14Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part4, List.all_cons, List.all_nil, case4SourceBlock14RowsPart4Item0, case4SourceBlock14RowsPart4Item1, case4SourceBlock14RowsPart4Item2, case4SourceBlock14RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart4 :
    case4RowsForBlock14Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart4Item0 (case4BoolAndTrue case4SourceBlock14KeysPart4Item1 (case4BoolAndTrue case4SourceBlock14KeysPart4Item2 (case4BoolAndTrue case4SourceBlock14KeysPart4Item3 rfl))))

theorem case4SourceBlock14RowsPart5Item0 : case4RowOk ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock14KeysPart5Item0 : decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock14RowsPart5Item1 : case4RowOk ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock14KeysPart5Item1 : decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock14RowsPart5Item2 : case4RowOk ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock14KeysPart5Item2 : decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock14RowsPart5Item3 : case4RowOk ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock14RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock14KeysPart5Item3 : decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock14RowsPart5 : case4RowsForBlock14Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part5, List.all_cons, List.all_nil, case4SourceBlock14RowsPart5Item0, case4SourceBlock14RowsPart5Item1, case4SourceBlock14RowsPart5Item2, case4SourceBlock14RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock14KeysPart5 :
    case4RowsForBlock14Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart5Item0 (case4BoolAndTrue case4SourceBlock14KeysPart5Item1 (case4BoolAndTrue case4SourceBlock14KeysPart5Item2 (case4BoolAndTrue case4SourceBlock14KeysPart5Item3 rfl))))

private theorem case4SourceBlock14RowsPart6Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 14) case4BEntry77.2) = true := by decide +kernel

theorem case4SourceBlock14RowsPart6Item0 : case4RowOk ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero case4SourceBlock14RowsPart6Item0_batch)
theorem case4SourceBlock14KeysPart6Item0 : decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock14RowsPart6 : case4RowsForBlock14Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock14Part6, List.all_cons, List.all_nil, case4SourceBlock14RowsPart6Item0, Bool.true_and]

theorem case4SourceBlock14KeysPart6 :
    case4RowsForBlock14Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock14KeysPart6Item0 rfl)

theorem case4SourceBlock14Rows :
    case4RangeCheck case4ActualBlockRowsOK 14 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock14.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock14RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock14RowsPart0 p hp

theorem case4SourceBlock14Keys :
    case4RangeCheck case4ActualBlockKeysOK 14 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock14KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock14KeysPart0 p hp


theorem case4SourceBlock15Enum :
    case4RangeCheck case4RowBlockCheck 15 1 = true :=
  case4BoundedRows_check 15 (by decide +kernel)

private theorem case4SourceBlock15RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry11.2))) && (((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry65.2)))) = true := by decide +kernel

theorem case4SourceBlock15RowsPart0Item0 : case4RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock15KeysPart0Item0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock15RowsPart0Item1 : case4RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock15KeysPart0Item1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock15RowsPart0Item2 : case4RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock15KeysPart0Item2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock15RowsPart0Item3 : case4RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock15KeysPart0Item3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock15RowsPart0 : case4RowsForBlock15Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part0, List.all_cons, List.all_nil, case4SourceBlock15RowsPart0Item0, case4SourceBlock15RowsPart0Item1, case4SourceBlock15RowsPart0Item2, case4SourceBlock15RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart0 :
    case4RowsForBlock15Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart0Item0 (case4BoolAndTrue case4SourceBlock15KeysPart0Item1 (case4BoolAndTrue case4SourceBlock15KeysPart0Item2 (case4BoolAndTrue case4SourceBlock15KeysPart0Item3 rfl))))

theorem case4SourceBlock15RowsPart1Item0 : case4RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock15KeysPart1Item0 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock15RowsPart1Item1 : case4RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock15KeysPart1Item1 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock15RowsPart1Item2 : case4RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock15KeysPart1Item2 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock15RowsPart1Item3 : case4RowOk ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock15KeysPart1Item3 : decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock15RowsPart1 : case4RowsForBlock15Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part1, List.all_cons, List.all_nil, case4SourceBlock15RowsPart1Item0, case4SourceBlock15RowsPart1Item1, case4SourceBlock15RowsPart1Item2, case4SourceBlock15RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart1 :
    case4RowsForBlock15Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart1Item0 (case4BoolAndTrue case4SourceBlock15KeysPart1Item1 (case4BoolAndTrue case4SourceBlock15KeysPart1Item2 (case4BoolAndTrue case4SourceBlock15KeysPart1Item3 rfl))))

private theorem case4SourceBlock15RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry80.2))) && (((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry72.2)))) = true := by decide +kernel

theorem case4SourceBlock15RowsPart2Item0 : case4RowOk ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock15KeysPart2Item0 : decide (((15,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock15RowsPart2Item1 : case4RowOk ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock15KeysPart2Item1 : decide (((15,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock15RowsPart2Item2 : case4RowOk ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock15KeysPart2Item2 : decide (((15,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock15RowsPart2Item3 : case4RowOk ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock15KeysPart2Item3 : decide (((15,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock15RowsPart2 : case4RowsForBlock15Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part2, List.all_cons, List.all_nil, case4SourceBlock15RowsPart2Item0, case4SourceBlock15RowsPart2Item1, case4SourceBlock15RowsPart2Item2, case4SourceBlock15RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart2 :
    case4RowsForBlock15Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart2Item0 (case4BoolAndTrue case4SourceBlock15KeysPart2Item1 (case4BoolAndTrue case4SourceBlock15KeysPart2Item2 (case4BoolAndTrue case4SourceBlock15KeysPart2Item3 rfl))))

theorem case4SourceBlock15RowsPart3Item0 : case4RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock15KeysPart3Item0 : decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock15RowsPart3Item1 : case4RowOk ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock15KeysPart3Item1 : decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock15RowsPart3Item2 : case4RowOk ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock15KeysPart3Item2 : decide (((15,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock15RowsPart3Item3 : case4RowOk ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock15KeysPart3Item3 : decide (((15,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock15RowsPart3 : case4RowsForBlock15Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part3, List.all_cons, List.all_nil, case4SourceBlock15RowsPart3Item0, case4SourceBlock15RowsPart3Item1, case4SourceBlock15RowsPart3Item2, case4SourceBlock15RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart3 :
    case4RowsForBlock15Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart3Item0 (case4BoolAndTrue case4SourceBlock15KeysPart3Item1 (case4BoolAndTrue case4SourceBlock15KeysPart3Item2 (case4BoolAndTrue case4SourceBlock15KeysPart3Item3 rfl))))

private theorem case4SourceBlock15RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry81.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry75.2))) && (((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry83.2)))) = true := by decide +kernel

theorem case4SourceBlock15RowsPart4Item0 : case4RowOk ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock15KeysPart4Item0 : decide (((15,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock15RowsPart4Item1 : case4RowOk ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock15KeysPart4Item1 : decide (((15,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock15RowsPart4Item2 : case4RowOk ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock15KeysPart4Item2 : decide (((15,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock15RowsPart4Item3 : case4RowOk ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock15KeysPart4Item3 : decide (((15,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock15RowsPart4 : case4RowsForBlock15Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part4, List.all_cons, List.all_nil, case4SourceBlock15RowsPart4Item0, case4SourceBlock15RowsPart4Item1, case4SourceBlock15RowsPart4Item2, case4SourceBlock15RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart4 :
    case4RowsForBlock15Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart4Item0 (case4BoolAndTrue case4SourceBlock15KeysPart4Item1 (case4BoolAndTrue case4SourceBlock15KeysPart4Item2 (case4BoolAndTrue case4SourceBlock15KeysPart4Item3 rfl))))

theorem case4SourceBlock15RowsPart5Item0 : case4RowOk ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock15KeysPart5Item0 : decide (((15,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock15RowsPart5Item1 : case4RowOk ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock15KeysPart5Item1 : decide (((15,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock15RowsPart5Item2 : case4RowOk ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock15KeysPart5Item2 : decide (((15,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock15RowsPart5Item3 : case4RowOk ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock15KeysPart5Item3 : decide (((15,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock15RowsPart5 : case4RowsForBlock15Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part5, List.all_cons, List.all_nil, case4SourceBlock15RowsPart5Item0, case4SourceBlock15RowsPart5Item1, case4SourceBlock15RowsPart5Item2, case4SourceBlock15RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock15KeysPart5 :
    case4RowsForBlock15Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart5Item0 (case4BoolAndTrue case4SourceBlock15KeysPart5Item1 (case4BoolAndTrue case4SourceBlock15KeysPart5Item2 (case4BoolAndTrue case4SourceBlock15KeysPart5Item3 rfl))))

private theorem case4SourceBlock15RowsPart6Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry91.2) && ((sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry92.2) && (sparseRow (case4LookupBlock case4BlockCache 15) case4BEntry78.2))) = true := by decide +kernel

theorem case4SourceBlock15RowsPart6Item0 : case4RowOk ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock15RowsPart6Item0_batch).1)
theorem case4SourceBlock15KeysPart6Item0 : decide (((15,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock15RowsPart6Item1 : case4RowOk ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart6Item0_batch).2).1)
theorem case4SourceBlock15KeysPart6Item1 : decide (((15,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock15RowsPart6Item2 : case4RowOk ((15,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((15,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock15RowsPart6Item0_batch).2).2)
theorem case4SourceBlock15KeysPart6Item2 : decide (((15,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((15,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock15RowsPart6 : case4RowsForBlock15Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock15Part6, List.all_cons, List.all_nil, case4SourceBlock15RowsPart6Item0, case4SourceBlock15RowsPart6Item1, case4SourceBlock15RowsPart6Item2, Bool.true_and]

theorem case4SourceBlock15KeysPart6 :
    case4RowsForBlock15Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((15,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((15,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock15KeysPart6Item0 (case4BoolAndTrue case4SourceBlock15KeysPart6Item1 (case4BoolAndTrue case4SourceBlock15KeysPart6Item2 rfl)))

theorem case4SourceBlock15Rows :
    case4RangeCheck case4ActualBlockRowsOK 15 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock15.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock15RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock15RowsPart0 p hp

theorem case4SourceBlock15Keys :
    case4RangeCheck case4ActualBlockKeysOK 15 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock15.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock15 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock15KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock15KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
