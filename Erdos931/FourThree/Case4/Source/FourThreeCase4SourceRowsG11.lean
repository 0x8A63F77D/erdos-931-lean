module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock18Enum :
    case4RangeCheck case4RowBlockCheck 18 1 = true :=
  case4BoundedRows_check 18 (by decide +kernel)

private theorem case4SourceBlock18RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock18RowsPart0Item0 : case4RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock18KeysPart0Item0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock18RowsPart0Item1 : case4RowOk ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock18KeysPart0Item1 : decide (((18,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock18RowsPart0Item2 : case4RowOk ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock18KeysPart0Item2 : decide (((18,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock18RowsPart0Item3 : case4RowOk ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock18KeysPart0Item3 : decide (((18,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock18RowsPart0 : case4RowsForBlock18Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part0, List.all_cons, List.all_nil, case4SourceBlock18RowsPart0Item0, case4SourceBlock18RowsPart0Item1, case4SourceBlock18RowsPart0Item2, case4SourceBlock18RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart0 :
    case4RowsForBlock18Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart0Item0 (case4BoolAndTrue case4SourceBlock18KeysPart0Item1 (case4BoolAndTrue case4SourceBlock18KeysPart0Item2 (case4BoolAndTrue case4SourceBlock18KeysPart0Item3 rfl))))

theorem case4SourceBlock18RowsPart1Item0 : case4RowOk ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock18KeysPart1Item0 : decide (((18,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock18RowsPart1Item1 : case4RowOk ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock18KeysPart1Item1 : decide (((18,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock18RowsPart1Item2 : case4RowOk ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock18KeysPart1Item2 : decide (((18,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock18RowsPart1Item3 : case4RowOk ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock18KeysPart1Item3 : decide (((18,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock18RowsPart1 : case4RowsForBlock18Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part1, List.all_cons, List.all_nil, case4SourceBlock18RowsPart1Item0, case4SourceBlock18RowsPart1Item1, case4SourceBlock18RowsPart1Item2, case4SourceBlock18RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart1 :
    case4RowsForBlock18Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart1Item0 (case4BoolAndTrue case4SourceBlock18KeysPart1Item1 (case4BoolAndTrue case4SourceBlock18KeysPart1Item2 (case4BoolAndTrue case4SourceBlock18KeysPart1Item3 rfl))))

private theorem case4SourceBlock18RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry12.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry13.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry14.2))) && (((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry15.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry16.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry21.2)))) = true := by decide +kernel

theorem case4SourceBlock18RowsPart2Item0 : case4RowOk ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock18KeysPart2Item0 : decide (((18,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock18RowsPart2Item1 : case4RowOk ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock18KeysPart2Item1 : decide (((18,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock18RowsPart2Item2 : case4RowOk ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock18KeysPart2Item2 : decide (((18,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock18RowsPart2Item3 : case4RowOk ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock18KeysPart2Item3 : decide (((18,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock18RowsPart2 : case4RowsForBlock18Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part2, List.all_cons, List.all_nil, case4SourceBlock18RowsPart2Item0, case4SourceBlock18RowsPart2Item1, case4SourceBlock18RowsPart2Item2, case4SourceBlock18RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart2 :
    case4RowsForBlock18Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart2Item0 (case4BoolAndTrue case4SourceBlock18KeysPart2Item1 (case4BoolAndTrue case4SourceBlock18KeysPart2Item2 (case4BoolAndTrue case4SourceBlock18KeysPart2Item3 rfl))))

theorem case4SourceBlock18RowsPart3Item0 : case4RowOk ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock18KeysPart3Item0 : decide (((18,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock18RowsPart3Item1 : case4RowOk ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock18KeysPart3Item1 : decide (((18,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock18RowsPart3Item2 : case4RowOk ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock18KeysPart3Item2 : decide (((18,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock18RowsPart3Item3 : case4RowOk ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock18KeysPart3Item3 : decide (((18,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock18RowsPart3 : case4RowsForBlock18Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part3, List.all_cons, List.all_nil, case4SourceBlock18RowsPart3Item0, case4SourceBlock18RowsPart3Item1, case4SourceBlock18RowsPart3Item2, case4SourceBlock18RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart3 :
    case4RowsForBlock18Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart3Item0 (case4BoolAndTrue case4SourceBlock18KeysPart3Item1 (case4BoolAndTrue case4SourceBlock18KeysPart3Item2 (case4BoolAndTrue case4SourceBlock18KeysPart3Item3 rfl))))

private theorem case4SourceBlock18RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry23.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry27.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry28.2))) && (((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry36.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry37.2)) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry38.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry42.2)))) = true := by decide +kernel

theorem case4SourceBlock18RowsPart4Item0 : case4RowOk ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock18KeysPart4Item0 : decide (((18,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock18RowsPart4Item1 : case4RowOk ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock18KeysPart4Item1 : decide (((18,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock18RowsPart4Item2 : case4RowOk ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock18KeysPart4Item2 : decide (((18,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock18RowsPart4Item3 : case4RowOk ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock18KeysPart4Item3 : decide (((18,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock18RowsPart4 : case4RowsForBlock18Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part4, List.all_cons, List.all_nil, case4SourceBlock18RowsPart4Item0, case4SourceBlock18RowsPart4Item1, case4SourceBlock18RowsPart4Item2, case4SourceBlock18RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart4 :
    case4RowsForBlock18Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart4Item0 (case4BoolAndTrue case4SourceBlock18KeysPart4Item1 (case4BoolAndTrue case4SourceBlock18KeysPart4Item2 (case4BoolAndTrue case4SourceBlock18KeysPart4Item3 rfl))))

theorem case4SourceBlock18RowsPart5Item0 : case4RowOk ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock18KeysPart5Item0 : decide (((18,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock18RowsPart5Item1 : case4RowOk ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock18KeysPart5Item1 : decide (((18,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock18RowsPart5Item2 : case4RowOk ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock18KeysPart5Item2 : decide (((18,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38 (by decide))

theorem case4SourceBlock18RowsPart5Item3 : case4RowOk ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock18KeysPart5Item3 : decide (((18,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42 (by decide))

theorem case4SourceBlock18RowsPart5 : case4RowsForBlock18Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part5, List.all_cons, List.all_nil, case4SourceBlock18RowsPart5Item0, case4SourceBlock18RowsPart5Item1, case4SourceBlock18RowsPart5Item2, case4SourceBlock18RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart5 :
    case4RowsForBlock18Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart5Item0 (case4BoolAndTrue case4SourceBlock18KeysPart5Item1 (case4BoolAndTrue case4SourceBlock18KeysPart5Item2 (case4BoolAndTrue case4SourceBlock18KeysPart5Item3 rfl))))

private theorem case4SourceBlock18RowsPart6Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry62.2) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry64.2))) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry65.2) && ((sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 18) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock18RowsPart6Item0 : case4RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).1).1)
theorem case4SourceBlock18KeysPart6Item0 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock18RowsPart6Item1 : case4RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock18KeysPart6Item1 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock18RowsPart6Item2 : case4RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock18KeysPart6Item2 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock18RowsPart6Item3 : case4RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).2).1)
theorem case4SourceBlock18KeysPart6Item3 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock18RowsPart6 : case4RowsForBlock18Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part6, List.all_cons, List.all_nil, case4SourceBlock18RowsPart6Item0, case4SourceBlock18RowsPart6Item1, case4SourceBlock18RowsPart6Item2, case4SourceBlock18RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock18KeysPart6 :
    case4RowsForBlock18Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart6Item0 (case4BoolAndTrue case4SourceBlock18KeysPart6Item1 (case4BoolAndTrue case4SourceBlock18KeysPart6Item2 (case4BoolAndTrue case4SourceBlock18KeysPart6Item3 rfl))))

theorem case4SourceBlock18RowsPart7Item0 : case4RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock18KeysPart7Item0 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock18RowsPart7Item1 : case4RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock18RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock18KeysPart7Item1 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock18RowsPart7 : case4RowsForBlock18Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock18Part7, List.all_cons, List.all_nil, case4SourceBlock18RowsPart7Item0, case4SourceBlock18RowsPart7Item1, Bool.true_and]

theorem case4SourceBlock18KeysPart7 :
    case4RowsForBlock18Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock18KeysPart7Item0 (case4BoolAndTrue case4SourceBlock18KeysPart7Item1 rfl))

theorem case4SourceBlock18Rows :
    case4RangeCheck case4ActualBlockRowsOK 18 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock18.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock18RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock18RowsPart0 p hp

theorem case4SourceBlock18Keys :
    case4RangeCheck case4ActualBlockKeysOK 18 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock18.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock18KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock18KeysPart0 p hp


theorem case4SourceBlock19Enum :
    case4RangeCheck case4RowBlockCheck 19 1 = true :=
  case4BoundedRows_check 19 (by decide +kernel)

private theorem case4SourceBlock19RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry12.2)))) = true := by decide +kernel

theorem case4SourceBlock19RowsPart0Item0 : case4RowOk ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock19KeysPart0Item0 : decide (((19,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock19RowsPart0Item1 : case4RowOk ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock19KeysPart0Item1 : decide (((19,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock19RowsPart0Item2 : case4RowOk ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock19KeysPart0Item2 : decide (((19,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock19RowsPart0Item3 : case4RowOk ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock19KeysPart0Item3 : decide (((19,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock19RowsPart0 : case4RowsForBlock19Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part0, List.all_cons, List.all_nil, case4SourceBlock19RowsPart0Item0, case4SourceBlock19RowsPart0Item1, case4SourceBlock19RowsPart0Item2, case4SourceBlock19RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock19KeysPart0 :
    case4RowsForBlock19Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart0Item0 (case4BoolAndTrue case4SourceBlock19KeysPart0Item1 (case4BoolAndTrue case4SourceBlock19KeysPart0Item2 (case4BoolAndTrue case4SourceBlock19KeysPart0Item3 rfl))))

theorem case4SourceBlock19RowsPart1Item0 : case4RowOk ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock19KeysPart1Item0 : decide (((19,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock19RowsPart1Item1 : case4RowOk ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock19KeysPart1Item1 : decide (((19,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock19RowsPart1Item2 : case4RowOk ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock19KeysPart1Item2 : decide (((19,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock19RowsPart1Item3 : case4RowOk ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock19KeysPart1Item3 : decide (((19,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock19RowsPart1 : case4RowsForBlock19Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part1, List.all_cons, List.all_nil, case4SourceBlock19RowsPart1Item0, case4SourceBlock19RowsPart1Item1, case4SourceBlock19RowsPart1Item2, case4SourceBlock19RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock19KeysPart1 :
    case4RowsForBlock19Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart1Item0 (case4BoolAndTrue case4SourceBlock19KeysPart1Item1 (case4BoolAndTrue case4SourceBlock19KeysPart1Item2 (case4BoolAndTrue case4SourceBlock19KeysPart1Item3 rfl))))

private theorem case4SourceBlock19RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry13.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry14.2)) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry21.2))) && (((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry65.2)))) = true := by decide +kernel

theorem case4SourceBlock19RowsPart2Item0 : case4RowOk ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock19KeysPart2Item0 : decide (((19,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock19RowsPart2Item1 : case4RowOk ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock19KeysPart2Item1 : decide (((19,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock19RowsPart2Item2 : case4RowOk ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock19KeysPart2Item2 : decide (((19,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock19RowsPart2Item3 : case4RowOk ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock19KeysPart2Item3 : decide (((19,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock19RowsPart2 : case4RowsForBlock19Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part2, List.all_cons, List.all_nil, case4SourceBlock19RowsPart2Item0, case4SourceBlock19RowsPart2Item1, case4SourceBlock19RowsPart2Item2, case4SourceBlock19RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock19KeysPart2 :
    case4RowsForBlock19Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart2Item0 (case4BoolAndTrue case4SourceBlock19KeysPart2Item1 (case4BoolAndTrue case4SourceBlock19KeysPart2Item2 (case4BoolAndTrue case4SourceBlock19KeysPart2Item3 rfl))))

theorem case4SourceBlock19RowsPart3Item0 : case4RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock19KeysPart3Item0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock19RowsPart3Item1 : case4RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock19KeysPart3Item1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock19RowsPart3Item2 : case4RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock19KeysPart3Item2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock19RowsPart3Item3 : case4RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock19KeysPart3Item3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock19RowsPart3 : case4RowsForBlock19Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part3, List.all_cons, List.all_nil, case4SourceBlock19RowsPart3Item0, case4SourceBlock19RowsPart3Item1, case4SourceBlock19RowsPart3Item2, case4SourceBlock19RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock19KeysPart3 :
    case4RowsForBlock19Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart3Item0 (case4BoolAndTrue case4SourceBlock19KeysPart3Item1 (case4BoolAndTrue case4SourceBlock19KeysPart3Item2 (case4BoolAndTrue case4SourceBlock19KeysPart3Item3 rfl))))

private theorem case4SourceBlock19RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry70.2) && ((sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 19) case4BEntry74.2)))) = true := by decide +kernel

theorem case4SourceBlock19RowsPart4Item0 : case4RowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart4Item0_batch).1).1)
theorem case4SourceBlock19KeysPart4Item0 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock19RowsPart4Item1 : case4RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart4Item0_batch).1).2)
theorem case4SourceBlock19KeysPart4Item1 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock19RowsPart4Item2 : case4RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart4Item0_batch).2).1)
theorem case4SourceBlock19KeysPart4Item2 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock19RowsPart4Item3 : case4RowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock19KeysPart4Item3 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock19RowsPart4 : case4RowsForBlock19Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part4, List.all_cons, List.all_nil, case4SourceBlock19RowsPart4Item0, case4SourceBlock19RowsPart4Item1, case4SourceBlock19RowsPart4Item2, case4SourceBlock19RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock19KeysPart4 :
    case4RowsForBlock19Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart4Item0 (case4BoolAndTrue case4SourceBlock19KeysPart4Item1 (case4BoolAndTrue case4SourceBlock19KeysPart4Item2 (case4BoolAndTrue case4SourceBlock19KeysPart4Item3 rfl))))

theorem case4SourceBlock19RowsPart5Item0 : case4RowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock19RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock19KeysPart5Item0 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock19RowsPart5 : case4RowsForBlock19Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock19Part5, List.all_cons, List.all_nil, case4SourceBlock19RowsPart5Item0, Bool.true_and]

theorem case4SourceBlock19KeysPart5 :
    case4RowsForBlock19Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock19KeysPart5Item0 rfl)

theorem case4SourceBlock19Rows :
    case4RangeCheck case4ActualBlockRowsOK 19 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock19.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock19RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock19RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock19RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock19RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock19RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock19RowsPart0 p hp

theorem case4SourceBlock19Keys :
    case4RangeCheck case4ActualBlockKeysOK 19 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock19.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock19KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock19KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock19KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock19KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock19KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock19KeysPart0 p hp


theorem case4SourceBlock20Enum :
    case4RangeCheck case4RowBlockCheck 20 1 = true :=
  case4BoundedRows_check 20 (by decide +kernel)

private theorem case4SourceBlock20RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry12.2)) && ((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock20RowsPart0Item0 : case4RowOk ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock20KeysPart0Item0 : decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock20RowsPart0Item1 : case4RowOk ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock20KeysPart0Item1 : decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock20RowsPart0Item2 : case4RowOk ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock20KeysPart0Item2 : decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock20RowsPart0Item3 : case4RowOk ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock20KeysPart0Item3 : decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock20RowsPart0 : case4RowsForBlock20Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock20Part0, List.all_cons, List.all_nil, case4SourceBlock20RowsPart0Item0, case4SourceBlock20RowsPart0Item1, case4SourceBlock20RowsPart0Item2, case4SourceBlock20RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock20KeysPart0 :
    case4RowsForBlock20Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock20KeysPart0Item0 (case4BoolAndTrue case4SourceBlock20KeysPart0Item1 (case4BoolAndTrue case4SourceBlock20KeysPart0Item2 (case4BoolAndTrue case4SourceBlock20KeysPart0Item3 rfl))))

theorem case4SourceBlock20RowsPart1Item0 : case4RowOk ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock20KeysPart1Item0 : decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock20RowsPart1Item1 : case4RowOk ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock20KeysPart1Item1 : decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock20RowsPart1Item2 : case4RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock20KeysPart1Item2 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock20RowsPart1Item3 : case4RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock20KeysPart1Item3 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock20RowsPart1 : case4RowsForBlock20Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock20Part1, List.all_cons, List.all_nil, case4SourceBlock20RowsPart1Item0, case4SourceBlock20RowsPart1Item1, case4SourceBlock20RowsPart1Item2, case4SourceBlock20RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock20KeysPart1 :
    case4RowsForBlock20Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock20KeysPart1Item0 (case4BoolAndTrue case4SourceBlock20KeysPart1Item1 (case4BoolAndTrue case4SourceBlock20KeysPart1Item2 (case4BoolAndTrue case4SourceBlock20KeysPart1Item3 rfl))))

private theorem case4SourceBlock20RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry67.2))) && (((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry72.2)))) = true := by decide +kernel

theorem case4SourceBlock20RowsPart2Item0 : case4RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock20KeysPart2Item0 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock20RowsPart2Item1 : case4RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock20KeysPart2Item1 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock20RowsPart2Item2 : case4RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock20KeysPart2Item2 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock20RowsPart2Item3 : case4RowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock20KeysPart2Item3 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock20RowsPart2 : case4RowsForBlock20Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock20Part2, List.all_cons, List.all_nil, case4SourceBlock20RowsPart2Item0, case4SourceBlock20RowsPart2Item1, case4SourceBlock20RowsPart2Item2, case4SourceBlock20RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock20KeysPart2 :
    case4RowsForBlock20Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock20KeysPart2Item0 (case4BoolAndTrue case4SourceBlock20KeysPart2Item1 (case4BoolAndTrue case4SourceBlock20KeysPart2Item2 (case4BoolAndTrue case4SourceBlock20KeysPart2Item3 rfl))))

theorem case4SourceBlock20RowsPart3Item0 : case4RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock20KeysPart3Item0 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock20RowsPart3Item1 : case4RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock20KeysPart3Item1 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock20RowsPart3Item2 : case4RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock20KeysPart3Item2 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock20RowsPart3Item3 : case4RowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock20RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock20KeysPart3Item3 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock20RowsPart3 : case4RowsForBlock20Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock20Part3, List.all_cons, List.all_nil, case4SourceBlock20RowsPart3Item0, case4SourceBlock20RowsPart3Item1, case4SourceBlock20RowsPart3Item2, case4SourceBlock20RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock20KeysPart3 :
    case4RowsForBlock20Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock20KeysPart3Item0 (case4BoolAndTrue case4SourceBlock20KeysPart3Item1 (case4BoolAndTrue case4SourceBlock20KeysPart3Item2 (case4BoolAndTrue case4SourceBlock20KeysPart3Item3 rfl))))

private theorem case4SourceBlock20RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 20) case4BEntry75.2)) = true := by decide +kernel

theorem case4SourceBlock20RowsPart4Item0 : case4RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock20RowsPart4Item0_batch).1)
theorem case4SourceBlock20KeysPart4Item0 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock20RowsPart4Item1 : case4RowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock20RowsPart4Item0_batch).2)
theorem case4SourceBlock20KeysPart4Item1 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock20RowsPart4 : case4RowsForBlock20Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock20Part4, List.all_cons, List.all_nil, case4SourceBlock20RowsPart4Item0, case4SourceBlock20RowsPart4Item1, Bool.true_and]

theorem case4SourceBlock20KeysPart4 :
    case4RowsForBlock20Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock20KeysPart4Item0 (case4BoolAndTrue case4SourceBlock20KeysPart4Item1 rfl))

theorem case4SourceBlock20Rows :
    case4RangeCheck case4ActualBlockRowsOK 20 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock20.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock20RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock20RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock20RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock20RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock20RowsPart0 p hp

theorem case4SourceBlock20Keys :
    case4RangeCheck case4ActualBlockKeysOK 20 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock20.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock20KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock20KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock20KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock20KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock20KeysPart0 p hp


theorem case4SourceBlock21Enum :
    case4RangeCheck case4RowBlockCheck 21 1 = true :=
  case4BoundedRows_check 21 (by decide +kernel)

private theorem case4SourceBlock21RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry63.2))) && (((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry67.2)))) = true := by decide +kernel

theorem case4SourceBlock21RowsPart0Item0 : case4RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock21KeysPart0Item0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock21RowsPart0Item1 : case4RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock21KeysPart0Item1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock21RowsPart0Item2 : case4RowOk ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock21KeysPart0Item2 : decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock21RowsPart0Item3 : case4RowOk ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock21KeysPart0Item3 : decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock21RowsPart0 : case4RowsForBlock21Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock21Part0, List.all_cons, List.all_nil, case4SourceBlock21RowsPart0Item0, case4SourceBlock21RowsPart0Item1, case4SourceBlock21RowsPart0Item2, case4SourceBlock21RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock21KeysPart0 :
    case4RowsForBlock21Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock21KeysPart0Item0 (case4BoolAndTrue case4SourceBlock21KeysPart0Item1 (case4BoolAndTrue case4SourceBlock21KeysPart0Item2 (case4BoolAndTrue case4SourceBlock21KeysPart0Item3 rfl))))

theorem case4SourceBlock21RowsPart1Item0 : case4RowOk ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock21KeysPart1Item0 : decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock21RowsPart1Item1 : case4RowOk ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock21KeysPart1Item1 : decide (((21,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock21RowsPart1Item2 : case4RowOk ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock21KeysPart1Item2 : decide (((21,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock21RowsPart1Item3 : case4RowOk ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock21KeysPart1Item3 : decide (((21,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock21RowsPart1 : case4RowsForBlock21Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock21Part1, List.all_cons, List.all_nil, case4SourceBlock21RowsPart1Item0, case4SourceBlock21RowsPart1Item1, case4SourceBlock21RowsPart1Item2, case4SourceBlock21RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock21KeysPart1 :
    case4RowsForBlock21Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock21KeysPart1Item0 (case4BoolAndTrue case4SourceBlock21KeysPart1Item1 (case4BoolAndTrue case4SourceBlock21KeysPart1Item2 (case4BoolAndTrue case4SourceBlock21KeysPart1Item3 rfl))))

private theorem case4SourceBlock21RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry71.2))) && (((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry73.2)) && ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry75.2)))) = true := by decide +kernel

theorem case4SourceBlock21RowsPart2Item0 : case4RowOk ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock21KeysPart2Item0 : decide (((21,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock21RowsPart2Item1 : case4RowOk ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock21KeysPart2Item1 : decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock21RowsPart2Item2 : case4RowOk ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock21KeysPart2Item2 : decide (((21,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock21RowsPart2Item3 : case4RowOk ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock21KeysPart2Item3 : decide (((21,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock21RowsPart2 : case4RowsForBlock21Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock21Part2, List.all_cons, List.all_nil, case4SourceBlock21RowsPart2Item0, case4SourceBlock21RowsPart2Item1, case4SourceBlock21RowsPart2Item2, case4SourceBlock21RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock21KeysPart2 :
    case4RowsForBlock21Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock21KeysPart2Item0 (case4BoolAndTrue case4SourceBlock21KeysPart2Item1 (case4BoolAndTrue case4SourceBlock21KeysPart2Item2 (case4BoolAndTrue case4SourceBlock21KeysPart2Item3 rfl))))

theorem case4SourceBlock21RowsPart3Item0 : case4RowOk ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock21KeysPart3Item0 : decide (((21,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock21RowsPart3Item1 : case4RowOk ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock21KeysPart3Item1 : decide (((21,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock21RowsPart3Item2 : case4RowOk ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock21KeysPart3Item2 : decide (((21,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock21RowsPart3Item3 : case4RowOk ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock21KeysPart3Item3 : decide (((21,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock21RowsPart3 : case4RowsForBlock21Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock21Part3, List.all_cons, List.all_nil, case4SourceBlock21RowsPart3Item0, case4SourceBlock21RowsPart3Item1, case4SourceBlock21RowsPart3Item2, case4SourceBlock21RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock21KeysPart3 :
    case4RowsForBlock21Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock21KeysPart3Item0 (case4BoolAndTrue case4SourceBlock21KeysPart3Item1 (case4BoolAndTrue case4SourceBlock21KeysPart3Item2 (case4BoolAndTrue case4SourceBlock21KeysPart3Item3 rfl))))

private theorem case4SourceBlock21RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry76.2) && ((sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 21) case4BEntry91.2))) = true := by decide +kernel

theorem case4SourceBlock21RowsPart4Item0 : case4RowOk ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock21RowsPart4Item0_batch).1)
theorem case4SourceBlock21KeysPart4Item0 : decide (((21,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock21RowsPart4Item1 : case4RowOk ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart4Item0_batch).2).1)
theorem case4SourceBlock21KeysPart4Item1 : decide (((21,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock21RowsPart4Item2 : case4RowOk ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock21RowsPart4Item0_batch).2).2)
theorem case4SourceBlock21KeysPart4Item2 : decide (((21,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((21,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock21RowsPart4 : case4RowsForBlock21Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock21Part4, List.all_cons, List.all_nil, case4SourceBlock21RowsPart4Item0, case4SourceBlock21RowsPart4Item1, case4SourceBlock21RowsPart4Item2, Bool.true_and]

theorem case4SourceBlock21KeysPart4 :
    case4RowsForBlock21Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((21,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock21KeysPart4Item0 (case4BoolAndTrue case4SourceBlock21KeysPart4Item1 (case4BoolAndTrue case4SourceBlock21KeysPart4Item2 rfl)))

theorem case4SourceBlock21Rows :
    case4RangeCheck case4ActualBlockRowsOK 21 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock21.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock21RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock21RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock21RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock21RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock21RowsPart0 p hp

theorem case4SourceBlock21Keys :
    case4RangeCheck case4ActualBlockKeysOK 21 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock21.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock21KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock21KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock21KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock21KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock21KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
