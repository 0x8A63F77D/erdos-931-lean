module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock21Enum :
    case5RangeCheck case5RowBlockCheck 21 1 = true :=
  case5BoundedRows_check 21 (by decide +kernel)

private theorem case5SourceBlock21RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry7.2)))) = true := by decide +kernel

theorem case5SourceBlock21RowsPart0Item0 : case5RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock21KeysPart0Item0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock21RowsPart0Item1 : case5RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock21KeysPart0Item1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock21RowsPart0Item2 : case5RowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock21KeysPart0Item2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock21RowsPart0Item3 : case5RowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock21KeysPart0Item3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock21RowsPart0 : case5RowsForBlock21Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part0, List.all_cons, List.all_nil, case5SourceBlock21RowsPart0Item0, case5SourceBlock21RowsPart0Item1, case5SourceBlock21RowsPart0Item2, case5SourceBlock21RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart0 :
    case5RowsForBlock21Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart0Item0 (case5BoolAndTrue case5SourceBlock21KeysPart0Item1 (case5BoolAndTrue case5SourceBlock21KeysPart0Item2 (case5BoolAndTrue case5SourceBlock21KeysPart0Item3 rfl))))

theorem case5SourceBlock21RowsPart1Item0 : case5RowOk ((21,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock21KeysPart1Item0 : decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock21RowsPart1Item1 : case5RowOk ((21,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock21KeysPart1Item1 : decide (((21,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock21RowsPart1Item2 : case5RowOk ((21,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock21KeysPart1Item2 : decide (((21,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock21RowsPart1Item3 : case5RowOk ((21,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock21KeysPart1Item3 : decide (((21,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry7 case5BEntryMem7 (by decide))

theorem case5SourceBlock21RowsPart1 : case5RowsForBlock21Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part1, List.all_cons, List.all_nil, case5SourceBlock21RowsPart1Item0, case5SourceBlock21RowsPart1Item1, case5SourceBlock21RowsPart1Item2, case5SourceBlock21RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart1 :
    case5RowsForBlock21Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart1Item0 (case5BoolAndTrue case5SourceBlock21KeysPart1Item1 (case5BoolAndTrue case5SourceBlock21KeysPart1Item2 (case5BoolAndTrue case5SourceBlock21KeysPart1Item3 rfl))))

private theorem case5SourceBlock21RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry12.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry14.2))) && (((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry15.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry16.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry21.2)))) = true := by decide +kernel

theorem case5SourceBlock21RowsPart2Item0 : case5RowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock21KeysPart2Item0 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock21RowsPart2Item1 : case5RowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock21KeysPart2Item1 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock21RowsPart2Item2 : case5RowOk ((21,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock21KeysPart2Item2 : decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock21RowsPart2Item3 : case5RowOk ((21,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock21KeysPart2Item3 : decide (((21,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock21RowsPart2 : case5RowsForBlock21Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part2, List.all_cons, List.all_nil, case5SourceBlock21RowsPart2Item0, case5SourceBlock21RowsPart2Item1, case5SourceBlock21RowsPart2Item2, case5SourceBlock21RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart2 :
    case5RowsForBlock21Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart2Item0 (case5BoolAndTrue case5SourceBlock21KeysPart2Item1 (case5BoolAndTrue case5SourceBlock21KeysPart2Item2 (case5BoolAndTrue case5SourceBlock21KeysPart2Item3 rfl))))

theorem case5SourceBlock21RowsPart3Item0 : case5RowOk ((21,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock21KeysPart3Item0 : decide (((21,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock21RowsPart3Item1 : case5RowOk ((21,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock21KeysPart3Item1 : decide (((21,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry16 case5BEntryMem16 (by decide))

theorem case5SourceBlock21RowsPart3Item2 : case5RowOk ((21,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock21KeysPart3Item2 : decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock21RowsPart3Item3 : case5RowOk ((21,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock21KeysPart3Item3 : decide (((21,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock21RowsPart3 : case5RowsForBlock21Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part3, List.all_cons, List.all_nil, case5SourceBlock21RowsPart3Item0, case5SourceBlock21RowsPart3Item1, case5SourceBlock21RowsPart3Item2, case5SourceBlock21RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart3 :
    case5RowsForBlock21Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart3Item0 (case5BoolAndTrue case5SourceBlock21KeysPart3Item1 (case5BoolAndTrue case5SourceBlock21KeysPart3Item2 (case5BoolAndTrue case5SourceBlock21KeysPart3Item3 rfl))))

private theorem case5SourceBlock21RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry23.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry27.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry28.2))) && (((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry39.2)))) = true := by decide +kernel

theorem case5SourceBlock21RowsPart4Item0 : case5RowOk ((21,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock21KeysPart4Item0 : decide (((21,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock21RowsPart4Item1 : case5RowOk ((21,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock21KeysPart4Item1 : decide (((21,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry23 case5BEntryMem23 (by decide))

theorem case5SourceBlock21RowsPart4Item2 : case5RowOk ((21,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock21KeysPart4Item2 : decide (((21,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock21RowsPart4Item3 : case5RowOk ((21,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock21KeysPart4Item3 : decide (((21,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry28 case5BEntryMem28 (by decide))

theorem case5SourceBlock21RowsPart4 : case5RowsForBlock21Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part4, List.all_cons, List.all_nil, case5SourceBlock21RowsPart4Item0, case5SourceBlock21RowsPart4Item1, case5SourceBlock21RowsPart4Item2, case5SourceBlock21RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart4 :
    case5RowsForBlock21Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart4Item0 (case5BoolAndTrue case5SourceBlock21KeysPart4Item1 (case5BoolAndTrue case5SourceBlock21KeysPart4Item2 (case5BoolAndTrue case5SourceBlock21KeysPart4Item3 rfl))))

theorem case5SourceBlock21RowsPart5Item0 : case5RowOk ((21,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock21KeysPart5Item0 : decide (((21,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock21RowsPart5Item1 : case5RowOk ((21,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock21KeysPart5Item1 : decide (((21,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock21RowsPart5Item2 : case5RowOk ((21,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock21KeysPart5Item2 : decide (((21,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock21RowsPart5Item3 : case5RowOk ((21,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock21KeysPart5Item3 : decide (((21,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock21RowsPart5 : case5RowsForBlock21Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part5, List.all_cons, List.all_nil, case5SourceBlock21RowsPart5Item0, case5SourceBlock21RowsPart5Item1, case5SourceBlock21RowsPart5Item2, case5SourceBlock21RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart5 :
    case5RowsForBlock21Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart5Item0 (case5BoolAndTrue case5SourceBlock21KeysPart5Item1 (case5BoolAndTrue case5SourceBlock21KeysPart5Item2 (case5BoolAndTrue case5SourceBlock21KeysPart5Item3 rfl))))

private theorem case5SourceBlock21RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry40.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry44.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry45.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry46.2))) && (((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry50.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry56.2)) && ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry57.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry67.2)))) = true := by decide +kernel

theorem case5SourceBlock21RowsPart6Item0 : case5RowOk ((21,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock21KeysPart6Item0 : decide (((21,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry40 case5BEntryMem40 (by decide))

theorem case5SourceBlock21RowsPart6Item1 : case5RowOk ((21,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock21KeysPart6Item1 : decide (((21,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock21RowsPart6Item2 : case5RowOk ((21,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock21KeysPart6Item2 : decide (((21,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock21RowsPart6Item3 : case5RowOk ((21,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock21KeysPart6Item3 : decide (((21,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry46 case5BEntryMem46 (by decide))

theorem case5SourceBlock21RowsPart6 : case5RowsForBlock21Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part6, List.all_cons, List.all_nil, case5SourceBlock21RowsPart6Item0, case5SourceBlock21RowsPart6Item1, case5SourceBlock21RowsPart6Item2, case5SourceBlock21RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart6 :
    case5RowsForBlock21Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart6Item0 (case5BoolAndTrue case5SourceBlock21KeysPart6Item1 (case5BoolAndTrue case5SourceBlock21KeysPart6Item2 (case5BoolAndTrue case5SourceBlock21KeysPart6Item3 rfl))))

theorem case5SourceBlock21RowsPart7Item0 : case5RowOk ((21,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock21KeysPart7Item0 : decide (((21,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry50 case5BEntryMem50 (by decide))

theorem case5SourceBlock21RowsPart7Item1 : case5RowOk ((21,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock21KeysPart7Item1 : decide (((21,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56 (by decide))

theorem case5SourceBlock21RowsPart7Item2 : case5RowOk ((21,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock21KeysPart7Item2 : decide (((21,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry57 case5BEntryMem57 (by decide))

theorem case5SourceBlock21RowsPart7Item3 : case5RowOk ((21,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock21RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock21KeysPart7Item3 : decide (((21,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry67 case5BEntryMem67 (by decide))

theorem case5SourceBlock21RowsPart7 : case5RowsForBlock21Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part7, List.all_cons, List.all_nil, case5SourceBlock21RowsPart7Item0, case5SourceBlock21RowsPart7Item1, case5SourceBlock21RowsPart7Item2, case5SourceBlock21RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock21KeysPart7 :
    case5RowsForBlock21Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart7Item0 (case5BoolAndTrue case5SourceBlock21KeysPart7Item1 (case5BoolAndTrue case5SourceBlock21KeysPart7Item2 (case5BoolAndTrue case5SourceBlock21KeysPart7Item3 rfl))))

private theorem case5SourceBlock21RowsPart8Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 21) case5BEntry89.2)) = true := by decide +kernel

theorem case5SourceBlock21RowsPart8Item0 : case5RowOk ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock21RowsPart8Item0_batch).1)
theorem case5SourceBlock21KeysPart8Item0 : decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock21RowsPart8Item1 : case5RowOk ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock21RowsPart8Item0_batch).2)
theorem case5SourceBlock21KeysPart8Item1 : decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock21RowsPart8 : case5RowsForBlock21Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock21Part8, List.all_cons, List.all_nil, case5SourceBlock21RowsPart8Item0, case5SourceBlock21RowsPart8Item1, Bool.true_and]

theorem case5SourceBlock21KeysPart8 :
    case5RowsForBlock21Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock21KeysPart8Item0 (case5BoolAndTrue case5SourceBlock21KeysPart8Item1 rfl))

theorem case5SourceBlock21Rows :
    case5RangeCheck case5ActualBlockRowsOK 21 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock21.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock21RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock21RowsPart0 p hp

theorem case5SourceBlock21Keys :
    case5RangeCheck case5ActualBlockKeysOK 21 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock21.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock21 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock21KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock21KeysPart0 p hp


theorem case5SourceBlock22Enum :
    case5RangeCheck case5RowBlockCheck 22 1 = true :=
  case5BoundedRows_check 22 (by decide +kernel)

private theorem case5SourceBlock22RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry12.2)))) = true := by decide +kernel

theorem case5SourceBlock22RowsPart0Item0 : case5RowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock22KeysPart0Item0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock22RowsPart0Item1 : case5RowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock22KeysPart0Item1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock22RowsPart0Item2 : case5RowOk ((22,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock22KeysPart0Item2 : decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock22RowsPart0Item3 : case5RowOk ((22,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock22KeysPart0Item3 : decide (((22,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock22RowsPart0 : case5RowsForBlock22Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock22Part0, List.all_cons, List.all_nil, case5SourceBlock22RowsPart0Item0, case5SourceBlock22RowsPart0Item1, case5SourceBlock22RowsPart0Item2, case5SourceBlock22RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock22KeysPart0 :
    case5RowsForBlock22Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock22KeysPart0Item0 (case5BoolAndTrue case5SourceBlock22KeysPart0Item1 (case5BoolAndTrue case5SourceBlock22KeysPart0Item2 (case5BoolAndTrue case5SourceBlock22KeysPart0Item3 rfl))))

theorem case5SourceBlock22RowsPart1Item0 : case5RowOk ((22,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock22KeysPart1Item0 : decide (((22,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock22RowsPart1Item1 : case5RowOk ((22,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock22KeysPart1Item1 : decide (((22,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock22RowsPart1Item2 : case5RowOk ((22,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock22KeysPart1Item2 : decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock22RowsPart1Item3 : case5RowOk ((22,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock22KeysPart1Item3 : decide (((22,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock22RowsPart1 : case5RowsForBlock22Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock22Part1, List.all_cons, List.all_nil, case5SourceBlock22RowsPart1Item0, case5SourceBlock22RowsPart1Item1, case5SourceBlock22RowsPart1Item2, case5SourceBlock22RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock22KeysPart1 :
    case5RowsForBlock22Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock22KeysPart1Item0 (case5BoolAndTrue case5SourceBlock22KeysPart1Item1 (case5BoolAndTrue case5SourceBlock22KeysPart1Item2 (case5BoolAndTrue case5SourceBlock22KeysPart1Item3 rfl))))

private theorem case5SourceBlock22RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry14.2)) && ((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry21.2))) && (((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry90.2)))) = true := by decide +kernel

theorem case5SourceBlock22RowsPart2Item0 : case5RowOk ((22,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock22KeysPart2Item0 : decide (((22,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock22RowsPart2Item1 : case5RowOk ((22,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock22KeysPart2Item1 : decide (((22,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock22RowsPart2Item2 : case5RowOk ((22,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock22KeysPart2Item2 : decide (((22,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock22RowsPart2Item3 : case5RowOk ((22,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock22KeysPart2Item3 : decide (((22,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock22RowsPart2 : case5RowsForBlock22Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock22Part2, List.all_cons, List.all_nil, case5SourceBlock22RowsPart2Item0, case5SourceBlock22RowsPart2Item1, case5SourceBlock22RowsPart2Item2, case5SourceBlock22RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock22KeysPart2 :
    case5RowsForBlock22Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock22KeysPart2Item0 (case5BoolAndTrue case5SourceBlock22KeysPart2Item1 (case5BoolAndTrue case5SourceBlock22KeysPart2Item2 (case5BoolAndTrue case5SourceBlock22KeysPart2Item3 rfl))))

theorem case5SourceBlock22RowsPart3Item0 : case5RowOk ((22,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock22KeysPart3Item0 : decide (((22,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock22RowsPart3Item1 : case5RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock22KeysPart3Item1 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock22RowsPart3Item2 : case5RowOk ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock22KeysPart3Item2 : decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock22RowsPart3Item3 : case5RowOk ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock22RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock22KeysPart3Item3 : decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock22RowsPart3 : case5RowsForBlock22Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock22Part3, List.all_cons, List.all_nil, case5SourceBlock22RowsPart3Item0, case5SourceBlock22RowsPart3Item1, case5SourceBlock22RowsPart3Item2, case5SourceBlock22RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock22KeysPart3 :
    case5RowsForBlock22Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock22KeysPart3Item0 (case5BoolAndTrue case5SourceBlock22KeysPart3Item1 (case5BoolAndTrue case5SourceBlock22KeysPart3Item2 (case5BoolAndTrue case5SourceBlock22KeysPart3Item3 rfl))))

private theorem case5SourceBlock22RowsPart4Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 22) case5BEntry93.2) = true := by decide +kernel

theorem case5SourceBlock22RowsPart4Item0 : case5RowOk ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero case5SourceBlock22RowsPart4Item0_batch)
theorem case5SourceBlock22KeysPart4Item0 : decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock22RowsPart4 : case5RowsForBlock22Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock22Part4, List.all_cons, List.all_nil, case5SourceBlock22RowsPart4Item0, Bool.true_and]

theorem case5SourceBlock22KeysPart4 :
    case5RowsForBlock22Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock22KeysPart4Item0 rfl)

theorem case5SourceBlock22Rows :
    case5RangeCheck case5ActualBlockRowsOK 22 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock22.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock22RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock22RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock22RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock22RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock22RowsPart0 p hp

theorem case5SourceBlock22Keys :
    case5RangeCheck case5ActualBlockKeysOK 22 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock22.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock22 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock22KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock22KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock22KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock22KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock22KeysPart0 p hp


theorem case5SourceBlock23Enum :
    case5RangeCheck case5RowBlockCheck 23 1 = true :=
  case5BoundedRows_check 23 (by decide +kernel)

private theorem case5SourceBlock23RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry12.2)) && ((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry89.2)))) = true := by decide +kernel

theorem case5SourceBlock23RowsPart0Item0 : case5RowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock23KeysPart0Item0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock23RowsPart0Item1 : case5RowOk ((23,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock23KeysPart0Item1 : decide (((23,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock23RowsPart0Item2 : case5RowOk ((23,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock23KeysPart0Item2 : decide (((23,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock23RowsPart0Item3 : case5RowOk ((23,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock23KeysPart0Item3 : decide (((23,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock23RowsPart0 : case5RowsForBlock23Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock23Part0, List.all_cons, List.all_nil, case5SourceBlock23RowsPart0Item0, case5SourceBlock23RowsPart0Item1, case5SourceBlock23RowsPart0Item2, case5SourceBlock23RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock23KeysPart0 :
    case5RowsForBlock23Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock23KeysPart0Item0 (case5BoolAndTrue case5SourceBlock23KeysPart0Item1 (case5BoolAndTrue case5SourceBlock23KeysPart0Item2 (case5BoolAndTrue case5SourceBlock23KeysPart0Item3 rfl))))

theorem case5SourceBlock23RowsPart1Item0 : case5RowOk ((23,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock23KeysPart1Item0 : decide (((23,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock23RowsPart1Item1 : case5RowOk ((23,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock23KeysPart1Item1 : decide (((23,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock23RowsPart1Item2 : case5RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock23KeysPart1Item2 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock23RowsPart1Item3 : case5RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock23KeysPart1Item3 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock23RowsPart1 : case5RowsForBlock23Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock23Part1, List.all_cons, List.all_nil, case5SourceBlock23RowsPart1Item0, case5SourceBlock23RowsPart1Item1, case5SourceBlock23RowsPart1Item2, case5SourceBlock23RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock23KeysPart1 :
    case5RowsForBlock23Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock23KeysPart1Item0 (case5BoolAndTrue case5SourceBlock23KeysPart1Item1 (case5BoolAndTrue case5SourceBlock23KeysPart1Item2 (case5BoolAndTrue case5SourceBlock23KeysPart1Item3 rfl))))

private theorem case5SourceBlock23RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 23) case5BEntry94.2))) = true := by decide +kernel

theorem case5SourceBlock23RowsPart2Item0 : case5RowOk ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart2Item0_batch).1).1)
theorem case5SourceBlock23KeysPart2Item0 : decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock23RowsPart2Item1 : case5RowOk ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart2Item0_batch).1).2)
theorem case5SourceBlock23KeysPart2Item1 : decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock23RowsPart2Item2 : case5RowOk ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart2Item0_batch).2).1)
theorem case5SourceBlock23KeysPart2Item2 : decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock23RowsPart2Item3 : case5RowOk ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock23RowsPart2Item0_batch).2).2)
theorem case5SourceBlock23KeysPart2Item3 : decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock23RowsPart2 : case5RowsForBlock23Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock23Part2, List.all_cons, List.all_nil, case5SourceBlock23RowsPart2Item0, case5SourceBlock23RowsPart2Item1, case5SourceBlock23RowsPart2Item2, case5SourceBlock23RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock23KeysPart2 :
    case5RowsForBlock23Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock23KeysPart2Item0 (case5BoolAndTrue case5SourceBlock23KeysPart2Item1 (case5BoolAndTrue case5SourceBlock23KeysPart2Item2 (case5BoolAndTrue case5SourceBlock23KeysPart2Item3 rfl))))

theorem case5SourceBlock23Rows :
    case5RangeCheck case5ActualBlockRowsOK 23 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock23.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock23RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock23RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock23RowsPart0 p hp

theorem case5SourceBlock23Keys :
    case5RangeCheck case5ActualBlockKeysOK 23 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock23.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock23 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock23KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock23KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock23KeysPart0 p hp


theorem case5SourceBlock24Enum :
    case5RangeCheck case5RowBlockCheck 24 1 = true :=
  case5BoundedRows_check 24 (by decide +kernel)

private theorem case5SourceBlock24RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry89.2))) && (((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock24RowsPart0Item0 : case5RowOk ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock24KeysPart0Item0 : decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock24RowsPart0Item1 : case5RowOk ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock24KeysPart0Item1 : decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock24RowsPart0Item2 : case5RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock24KeysPart0Item2 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock24RowsPart0Item3 : case5RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock24KeysPart0Item3 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock24RowsPart0 : case5RowsForBlock24Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock24Part0, List.all_cons, List.all_nil, case5SourceBlock24RowsPart0Item0, case5SourceBlock24RowsPart0Item1, case5SourceBlock24RowsPart0Item2, case5SourceBlock24RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock24KeysPart0 :
    case5RowsForBlock24Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock24KeysPart0Item0 (case5BoolAndTrue case5SourceBlock24KeysPart0Item1 (case5BoolAndTrue case5SourceBlock24KeysPart0Item2 (case5BoolAndTrue case5SourceBlock24KeysPart0Item3 rfl))))

theorem case5SourceBlock24RowsPart1Item0 : case5RowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock24KeysPart1Item0 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock24RowsPart1Item1 : case5RowOk ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock24KeysPart1Item1 : decide (((24,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock24RowsPart1Item2 : case5RowOk ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock24KeysPart1Item2 : decide (((24,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock24RowsPart1Item3 : case5RowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock24KeysPart1Item3 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock24RowsPart1 : case5RowsForBlock24Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock24Part1, List.all_cons, List.all_nil, case5SourceBlock24RowsPart1Item0, case5SourceBlock24RowsPart1Item1, case5SourceBlock24RowsPart1Item2, case5SourceBlock24RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock24KeysPart1 :
    case5RowsForBlock24Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock24KeysPart1Item0 (case5BoolAndTrue case5SourceBlock24KeysPart1Item1 (case5BoolAndTrue case5SourceBlock24KeysPart1Item2 (case5BoolAndTrue case5SourceBlock24KeysPart1Item3 rfl))))

private theorem case5SourceBlock24RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry94.2) && ((sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 24) case5BEntry96.2))) = true := by decide +kernel

theorem case5SourceBlock24RowsPart2Item0 : case5RowOk ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock24RowsPart2Item0_batch).1)
theorem case5SourceBlock24KeysPart2Item0 : decide (((24,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock24RowsPart2Item1 : case5RowOk ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart2Item0_batch).2).1)
theorem case5SourceBlock24KeysPart2Item1 : decide (((24,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock24RowsPart2Item2 : case5RowOk ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock24RowsPart2Item0_batch).2).2)
theorem case5SourceBlock24KeysPart2Item2 : decide (((24,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((24,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock24RowsPart2 : case5RowsForBlock24Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock24Part2, List.all_cons, List.all_nil, case5SourceBlock24RowsPart2Item0, case5SourceBlock24RowsPart2Item1, case5SourceBlock24RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock24KeysPart2 :
    case5RowsForBlock24Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((24,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((24,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock24KeysPart2Item0 (case5BoolAndTrue case5SourceBlock24KeysPart2Item1 (case5BoolAndTrue case5SourceBlock24KeysPart2Item2 rfl)))

theorem case5SourceBlock24Rows :
    case5RangeCheck case5ActualBlockRowsOK 24 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock24.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock24RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock24RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock24RowsPart0 p hp

theorem case5SourceBlock24Keys :
    case5RangeCheck case5ActualBlockKeysOK 24 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock24.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock24 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock24KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock24KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock24KeysPart0 p hp


theorem case5SourceBlock25Enum :
    case5RangeCheck case5RowBlockCheck 25 1 = true :=
  case5BoundedRows_check 25 (by decide +kernel)

private theorem case5SourceBlock25RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock25RowsPart0Item0 : case5RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock25KeysPart0Item0 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock25RowsPart0Item1 : case5RowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock25KeysPart0Item1 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock25RowsPart0Item2 : case5RowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock25KeysPart0Item2 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock25RowsPart0Item3 : case5RowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock25KeysPart0Item3 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock25RowsPart0 : case5RowsForBlock25Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock25Part0, List.all_cons, List.all_nil, case5SourceBlock25RowsPart0Item0, case5SourceBlock25RowsPart0Item1, case5SourceBlock25RowsPart0Item2, case5SourceBlock25RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock25KeysPart0 :
    case5RowsForBlock25Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock25KeysPart0Item0 (case5BoolAndTrue case5SourceBlock25KeysPart0Item1 (case5BoolAndTrue case5SourceBlock25KeysPart0Item2 (case5BoolAndTrue case5SourceBlock25KeysPart0Item3 rfl))))

theorem case5SourceBlock25RowsPart1Item0 : case5RowOk ((25,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock25KeysPart1Item0 : decide (((25,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock25RowsPart1Item1 : case5RowOk ((25,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock25KeysPart1Item1 : decide (((25,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock25RowsPart1Item2 : case5RowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock25KeysPart1Item2 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock25RowsPart1Item3 : case5RowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock25KeysPart1Item3 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock25RowsPart1 : case5RowsForBlock25Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock25Part1, List.all_cons, List.all_nil, case5SourceBlock25RowsPart1Item0, case5SourceBlock25RowsPart1Item1, case5SourceBlock25RowsPart1Item2, case5SourceBlock25RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock25KeysPart1 :
    case5RowsForBlock25Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock25KeysPart1Item0 (case5BoolAndTrue case5SourceBlock25KeysPart1Item1 (case5BoolAndTrue case5SourceBlock25KeysPart1Item2 (case5BoolAndTrue case5SourceBlock25KeysPart1Item3 rfl))))

private theorem case5SourceBlock25RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry96.2) && ((sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry100.2) && (sparseRow (case5LookupBlock case5BlockCache 25) case5BEntry112.2)))) = true := by decide +kernel

theorem case5SourceBlock25RowsPart2Item0 : case5RowOk ((25,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart2Item0_batch).1).1)
theorem case5SourceBlock25KeysPart2Item0 : decide (((25,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock25RowsPart2Item1 : case5RowOk ((25,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart2Item0_batch).1).2)
theorem case5SourceBlock25KeysPart2Item1 : decide (((25,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock25RowsPart2Item2 : case5RowOk ((25,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart2Item0_batch).2).1)
theorem case5SourceBlock25KeysPart2Item2 : decide (((25,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock25RowsPart2Item3 : case5RowOk ((25,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock25KeysPart2Item3 : decide (((25,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock25RowsPart2 : case5RowsForBlock25Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock25Part2, List.all_cons, List.all_nil, case5SourceBlock25RowsPart2Item0, case5SourceBlock25RowsPart2Item1, case5SourceBlock25RowsPart2Item2, case5SourceBlock25RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock25KeysPart2 :
    case5RowsForBlock25Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((25,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock25KeysPart2Item0 (case5BoolAndTrue case5SourceBlock25KeysPart2Item1 (case5BoolAndTrue case5SourceBlock25KeysPart2Item2 (case5BoolAndTrue case5SourceBlock25KeysPart2Item3 rfl))))

theorem case5SourceBlock25RowsPart3Item0 : case5RowOk ((25,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((25,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock25RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock25KeysPart3Item0 : decide (((25,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((25,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock25RowsPart3 : case5RowsForBlock25Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock25Part3, List.all_cons, List.all_nil, case5SourceBlock25RowsPart3Item0, Bool.true_and]

theorem case5SourceBlock25KeysPart3 :
    case5RowsForBlock25Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((25,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock25KeysPart3Item0 rfl)

theorem case5SourceBlock25Rows :
    case5RangeCheck case5ActualBlockRowsOK 25 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock25.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock25RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock25RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock25RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock25RowsPart0 p hp

theorem case5SourceBlock25Keys :
    case5RangeCheck case5ActualBlockKeysOK 25 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock25.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock25 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock25KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock25KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock25KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock25KeysPart0 p hp


theorem case5SourceBlock26Enum :
    case5RangeCheck case5RowBlockCheck 26 1 = true :=
  case5BoundedRows_check 26 (by decide +kernel)

private theorem case5SourceBlock26RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock26RowsPart0Item0 : case5RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock26KeysPart0Item0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock26RowsPart0Item1 : case5RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock26KeysPart0Item1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock26RowsPart0Item2 : case5RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock26KeysPart0Item2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock26RowsPart0Item3 : case5RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock26KeysPart0Item3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock26RowsPart0 : case5RowsForBlock26Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock26Part0, List.all_cons, List.all_nil, case5SourceBlock26RowsPart0Item0, case5SourceBlock26RowsPart0Item1, case5SourceBlock26RowsPart0Item2, case5SourceBlock26RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock26KeysPart0 :
    case5RowsForBlock26Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock26KeysPart0Item0 (case5BoolAndTrue case5SourceBlock26KeysPart0Item1 (case5BoolAndTrue case5SourceBlock26KeysPart0Item2 (case5BoolAndTrue case5SourceBlock26KeysPart0Item3 rfl))))

theorem case5SourceBlock26RowsPart1Item0 : case5RowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock26KeysPart1Item0 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock26RowsPart1Item1 : case5RowOk ((26,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock26KeysPart1Item1 : decide (((26,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock26RowsPart1Item2 : case5RowOk ((26,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock26KeysPart1Item2 : decide (((26,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock26RowsPart1Item3 : case5RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock26KeysPart1Item3 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock26RowsPart1 : case5RowsForBlock26Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock26Part1, List.all_cons, List.all_nil, case5SourceBlock26RowsPart1Item0, case5SourceBlock26RowsPart1Item1, case5SourceBlock26RowsPart1Item2, case5SourceBlock26RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock26KeysPart1 :
    case5RowsForBlock26Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock26KeysPart1Item0 (case5BoolAndTrue case5SourceBlock26KeysPart1Item1 (case5BoolAndTrue case5SourceBlock26KeysPart1Item2 (case5BoolAndTrue case5SourceBlock26KeysPart1Item3 rfl))))

private theorem case5SourceBlock26RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry95.2)) && ((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry103.2))) && (((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry105.2)))) = true := by decide +kernel

theorem case5SourceBlock26RowsPart2Item0 : case5RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock26KeysPart2Item0 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock26RowsPart2Item1 : case5RowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock26KeysPart2Item1 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock26RowsPart2Item2 : case5RowOk ((26,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock26KeysPart2Item2 : decide (((26,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock26RowsPart2Item3 : case5RowOk ((26,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock26KeysPart2Item3 : decide (((26,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock26RowsPart2 : case5RowsForBlock26Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock26Part2, List.all_cons, List.all_nil, case5SourceBlock26RowsPart2Item0, case5SourceBlock26RowsPart2Item1, case5SourceBlock26RowsPart2Item2, case5SourceBlock26RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock26KeysPart2 :
    case5RowsForBlock26Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock26KeysPart2Item0 (case5BoolAndTrue case5SourceBlock26KeysPart2Item1 (case5BoolAndTrue case5SourceBlock26KeysPart2Item2 (case5BoolAndTrue case5SourceBlock26KeysPart2Item3 rfl))))

theorem case5SourceBlock26RowsPart3Item0 : case5RowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock26KeysPart3Item0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock26RowsPart3Item1 : case5RowOk ((26,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock26KeysPart3Item1 : decide (((26,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock26RowsPart3Item2 : case5RowOk ((26,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock26KeysPart3Item2 : decide (((26,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock26RowsPart3Item3 : case5RowOk ((26,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock26KeysPart3Item3 : decide (((26,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock26RowsPart3 : case5RowsForBlock26Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock26Part3, List.all_cons, List.all_nil, case5SourceBlock26RowsPart3Item0, case5SourceBlock26RowsPart3Item1, case5SourceBlock26RowsPart3Item2, case5SourceBlock26RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock26KeysPart3 :
    case5RowsForBlock26Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock26KeysPart3Item0 (case5BoolAndTrue case5SourceBlock26KeysPart3Item1 (case5BoolAndTrue case5SourceBlock26KeysPart3Item2 (case5BoolAndTrue case5SourceBlock26KeysPart3Item3 rfl))))

private theorem case5SourceBlock26RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry113.2)) && ((sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 26) case5BEntry123.2))) = true := by decide +kernel

theorem case5SourceBlock26RowsPart4Item0 : case5RowOk ((26,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart4Item0_batch).1).1)
theorem case5SourceBlock26KeysPart4Item0 : decide (((26,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock26RowsPart4Item1 : case5RowOk ((26,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart4Item0_batch).1).2)
theorem case5SourceBlock26KeysPart4Item1 : decide (((26,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock26RowsPart4Item2 : case5RowOk ((26,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart4Item0_batch).2).1)
theorem case5SourceBlock26KeysPart4Item2 : decide (((26,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock26RowsPart4Item3 : case5RowOk ((26,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((26,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock26RowsPart4Item0_batch).2).2)
theorem case5SourceBlock26KeysPart4Item3 : decide (((26,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((26,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock26RowsPart4 : case5RowsForBlock26Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock26Part4, List.all_cons, List.all_nil, case5SourceBlock26RowsPart4Item0, case5SourceBlock26RowsPart4Item1, case5SourceBlock26RowsPart4Item2, case5SourceBlock26RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock26KeysPart4 :
    case5RowsForBlock26Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((26,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((26,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock26KeysPart4Item0 (case5BoolAndTrue case5SourceBlock26KeysPart4Item1 (case5BoolAndTrue case5SourceBlock26KeysPart4Item2 (case5BoolAndTrue case5SourceBlock26KeysPart4Item3 rfl))))

theorem case5SourceBlock26Rows :
    case5RangeCheck case5ActualBlockRowsOK 26 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock26.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock26RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock26RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock26RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock26RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock26RowsPart0 p hp

theorem case5SourceBlock26Keys :
    case5RangeCheck case5ActualBlockKeysOK 26 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock26.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock26 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock26KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock26KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock26KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock26KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock26KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
