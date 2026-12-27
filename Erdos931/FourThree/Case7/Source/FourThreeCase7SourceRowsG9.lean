module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock12Enum :
    case7RangeCheck case7RowBlockCheck 12 1 = true :=
  case7BoundedRows_check 12 (by decide +kernel)

private theorem case7SourceBlock12RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry7.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart0Item0 : case7RowOk ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock12KeysPart0Item0 : decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock12RowsPart0Item1 : case7RowOk ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock12KeysPart0Item1 : decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock12RowsPart0Item2 : case7RowOk ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock12KeysPart0Item2 : decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock12RowsPart0Item3 : case7RowOk ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock12KeysPart0Item3 : decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock12RowsPart0 : case7RowsForBlock12Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part0, List.all_cons, List.all_nil, case7SourceBlock12RowsPart0Item0, case7SourceBlock12RowsPart0Item1, case7SourceBlock12RowsPart0Item2, case7SourceBlock12RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart0 :
    case7RowsForBlock12Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart0Item0 (case7BoolAndTrue case7SourceBlock12KeysPart0Item1 (case7BoolAndTrue case7SourceBlock12KeysPart0Item2 (case7BoolAndTrue case7SourceBlock12KeysPart0Item3 rfl))))

theorem case7SourceBlock12RowsPart1Item0 : case7RowOk ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock12KeysPart1Item0 : decide (((12,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock12RowsPart1Item1 : case7RowOk ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock12KeysPart1Item1 : decide (((12,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock12RowsPart1Item2 : case7RowOk ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart1Item2 : decide (((12,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock12RowsPart1Item3 : case7RowOk ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart1Item3 : decide (((12,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock12RowsPart1 : case7RowsForBlock12Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part1, List.all_cons, List.all_nil, case7SourceBlock12RowsPart1Item0, case7SourceBlock12RowsPart1Item1, case7SourceBlock12RowsPart1Item2, case7SourceBlock12RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart1 :
    case7RowsForBlock12Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart1Item0 (case7BoolAndTrue case7SourceBlock12KeysPart1Item1 (case7BoolAndTrue case7SourceBlock12KeysPart1Item2 (case7BoolAndTrue case7SourceBlock12KeysPart1Item3 rfl))))

private theorem case7SourceBlock12RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry8.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry11.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry13.2))) && (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry14.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry15.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry16.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry17.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart2Item0 : case7RowOk ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock12KeysPart2Item0 : decide (((12,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8 (by decide))

theorem case7SourceBlock12RowsPart2Item1 : case7RowOk ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock12KeysPart2Item1 : decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock12RowsPart2Item2 : case7RowOk ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock12KeysPart2Item2 : decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock12RowsPart2Item3 : case7RowOk ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock12KeysPart2Item3 : decide (((12,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock12RowsPart2 : case7RowsForBlock12Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part2, List.all_cons, List.all_nil, case7SourceBlock12RowsPart2Item0, case7SourceBlock12RowsPart2Item1, case7SourceBlock12RowsPart2Item2, case7SourceBlock12RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart2 :
    case7RowsForBlock12Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart2Item0 (case7BoolAndTrue case7SourceBlock12KeysPart2Item1 (case7BoolAndTrue case7SourceBlock12KeysPart2Item2 (case7BoolAndTrue case7SourceBlock12KeysPart2Item3 rfl))))

theorem case7SourceBlock12RowsPart3Item0 : case7RowOk ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock12KeysPart3Item0 : decide (((12,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock12RowsPart3Item1 : case7RowOk ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock12KeysPart3Item1 : decide (((12,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock12RowsPart3Item2 : case7RowOk ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart3Item2 : decide (((12,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock12RowsPart3Item3 : case7RowOk ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart3Item3 : decide (((12,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17 (by decide))

theorem case7SourceBlock12RowsPart3 : case7RowsForBlock12Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part3, List.all_cons, List.all_nil, case7SourceBlock12RowsPart3Item0, case7SourceBlock12RowsPart3Item1, case7SourceBlock12RowsPart3Item2, case7SourceBlock12RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart3 :
    case7RowsForBlock12Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart3Item0 (case7BoolAndTrue case7SourceBlock12KeysPart3Item1 (case7BoolAndTrue case7SourceBlock12KeysPart3Item2 (case7BoolAndTrue case7SourceBlock12KeysPart3Item3 rfl))))

private theorem case7SourceBlock12RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry21.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry23.2))) && (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry24.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry27.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry28.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry29.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart4Item0 : case7RowOk ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock12KeysPart4Item0 : decide (((12,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock12RowsPart4Item1 : case7RowOk ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock12KeysPart4Item1 : decide (((12,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock12RowsPart4Item2 : case7RowOk ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock12KeysPart4Item2 : decide (((12,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock12RowsPart4Item3 : case7RowOk ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock12KeysPart4Item3 : decide (((12,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock12RowsPart4 : case7RowsForBlock12Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part4, List.all_cons, List.all_nil, case7SourceBlock12RowsPart4Item0, case7SourceBlock12RowsPart4Item1, case7SourceBlock12RowsPart4Item2, case7SourceBlock12RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart4 :
    case7RowsForBlock12Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart4Item0 (case7BoolAndTrue case7SourceBlock12KeysPart4Item1 (case7BoolAndTrue case7SourceBlock12KeysPart4Item2 (case7BoolAndTrue case7SourceBlock12KeysPart4Item3 rfl))))

theorem case7SourceBlock12RowsPart5Item0 : case7RowOk ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock12KeysPart5Item0 : decide (((12,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24 (by decide))

theorem case7SourceBlock12RowsPart5Item1 : case7RowOk ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock12KeysPart5Item1 : decide (((12,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock12RowsPart5Item2 : case7RowOk ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart5Item2 : decide (((12,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock12RowsPart5Item3 : case7RowOk ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart5Item3 : decide (((12,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29 (by decide))

theorem case7SourceBlock12RowsPart5 : case7RowsForBlock12Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part5, List.all_cons, List.all_nil, case7SourceBlock12RowsPart5Item0, case7SourceBlock12RowsPart5Item1, case7SourceBlock12RowsPart5Item2, case7SourceBlock12RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart5 :
    case7RowsForBlock12Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart5Item0 (case7BoolAndTrue case7SourceBlock12KeysPart5Item1 (case7BoolAndTrue case7SourceBlock12KeysPart5Item2 (case7BoolAndTrue case7SourceBlock12KeysPart5Item3 rfl))))

private theorem case7SourceBlock12RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry32.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry36.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry37.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry38.2))) && (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry39.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry40.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry43.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry44.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart6Item0 : case7RowOk ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock12KeysPart6Item0 : decide (((12,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32 (by decide))

theorem case7SourceBlock12RowsPart6Item1 : case7RowOk ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock12KeysPart6Item1 : decide (((12,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock12RowsPart6Item2 : case7RowOk ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock12KeysPart6Item2 : decide (((12,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock12RowsPart6Item3 : case7RowOk ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock12KeysPart6Item3 : decide (((12,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock12RowsPart6 : case7RowsForBlock12Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part6, List.all_cons, List.all_nil, case7SourceBlock12RowsPart6Item0, case7SourceBlock12RowsPart6Item1, case7SourceBlock12RowsPart6Item2, case7SourceBlock12RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart6 :
    case7RowsForBlock12Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart6Item0 (case7BoolAndTrue case7SourceBlock12KeysPart6Item1 (case7BoolAndTrue case7SourceBlock12KeysPart6Item2 (case7BoolAndTrue case7SourceBlock12KeysPart6Item3 rfl))))

theorem case7SourceBlock12RowsPart7Item0 : case7RowOk ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock12KeysPart7Item0 : decide (((12,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39 (by decide))

theorem case7SourceBlock12RowsPart7Item1 : case7RowOk ((12,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock12KeysPart7Item1 : decide (((12,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40 (by decide))

theorem case7SourceBlock12RowsPart7Item2 : case7RowOk ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart7Item2 : decide (((12,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock12RowsPart7Item3 : case7RowOk ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart7Item3 : decide (((12,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44 (by decide))

theorem case7SourceBlock12RowsPart7 : case7RowsForBlock12Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part7, List.all_cons, List.all_nil, case7SourceBlock12RowsPart7Item0, case7SourceBlock12RowsPart7Item1, case7SourceBlock12RowsPart7Item2, case7SourceBlock12RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart7 :
    case7RowsForBlock12Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart7Item0 (case7BoolAndTrue case7SourceBlock12KeysPart7Item1 (case7BoolAndTrue case7SourceBlock12KeysPart7Item2 (case7BoolAndTrue case7SourceBlock12KeysPart7Item3 rfl))))

private theorem case7SourceBlock12RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry45.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry48.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry52.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry56.2))) && (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry68.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart8Item0 : case7RowOk ((12,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock12KeysPart8Item0 : decide (((12,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45 (by decide))

theorem case7SourceBlock12RowsPart8Item1 : case7RowOk ((12,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock12KeysPart8Item1 : decide (((12,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48 (by decide))

theorem case7SourceBlock12RowsPart8Item2 : case7RowOk ((12,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock12KeysPart8Item2 : decide (((12,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52 (by decide))

theorem case7SourceBlock12RowsPart8Item3 : case7RowOk ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock12KeysPart8Item3 : decide (((12,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock12RowsPart8 : case7RowsForBlock12Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part8, List.all_cons, List.all_nil, case7SourceBlock12RowsPart8Item0, case7SourceBlock12RowsPart8Item1, case7SourceBlock12RowsPart8Item2, case7SourceBlock12RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart8 :
    case7RowsForBlock12Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart8Item0 (case7BoolAndTrue case7SourceBlock12KeysPart8Item1 (case7BoolAndTrue case7SourceBlock12KeysPart8Item2 (case7BoolAndTrue case7SourceBlock12KeysPart8Item3 rfl))))

theorem case7SourceBlock12RowsPart9Item0 : case7RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock12KeysPart9Item0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock12RowsPart9Item1 : case7RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock12KeysPart9Item1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock12RowsPart9Item2 : case7RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart9Item2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock12RowsPart9Item3 : case7RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart9Item3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock12RowsPart9 : case7RowsForBlock12Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part9, List.all_cons, List.all_nil, case7SourceBlock12RowsPart9Item0, case7SourceBlock12RowsPart9Item1, case7SourceBlock12RowsPart9Item2, case7SourceBlock12RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart9 :
    case7RowsForBlock12Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart9Item0 (case7BoolAndTrue case7SourceBlock12KeysPart9Item1 (case7BoolAndTrue case7SourceBlock12KeysPart9Item2 (case7BoolAndTrue case7SourceBlock12KeysPart9Item3 rfl))))

private theorem case7SourceBlock12RowsPart10Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry72.2)) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry73.2) && ((sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 12) case7BEntry77.2)))) = true := by decide +kernel

theorem case7SourceBlock12RowsPart10Item0 : case7RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart10Item0_batch).1).1)
theorem case7SourceBlock12KeysPart10Item0 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock12RowsPart10Item1 : case7RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart10Item0_batch).1).2)
theorem case7SourceBlock12KeysPart10Item1 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock12RowsPart10Item2 : case7RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart10Item0_batch).2).1)
theorem case7SourceBlock12KeysPart10Item2 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock12RowsPart10Item3 : case7RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock12KeysPart10Item3 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock12RowsPart10 : case7RowsForBlock12Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part10, List.all_cons, List.all_nil, case7SourceBlock12RowsPart10Item0, case7SourceBlock12RowsPart10Item1, case7SourceBlock12RowsPart10Item2, case7SourceBlock12RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock12KeysPart10 :
    case7RowsForBlock12Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart10Item0 (case7BoolAndTrue case7SourceBlock12KeysPart10Item1 (case7BoolAndTrue case7SourceBlock12KeysPart10Item2 (case7BoolAndTrue case7SourceBlock12KeysPart10Item3 rfl))))

theorem case7SourceBlock12RowsPart11Item0 : case7RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock12RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock12KeysPart11Item0 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock12RowsPart11 : case7RowsForBlock12Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock12Part11, List.all_cons, List.all_nil, case7SourceBlock12RowsPart11Item0, Bool.true_and]

theorem case7SourceBlock12KeysPart11 :
    case7RowsForBlock12Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock12KeysPart11Item0 rfl)

theorem case7SourceBlock12Rows :
    case7RangeCheck case7ActualBlockRowsOK 12 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock12.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock12RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock12RowsPart0 p hp

theorem case7SourceBlock12Keys :
    case7RangeCheck case7ActualBlockKeysOK 12 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock12KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock12KeysPart0 p hp


theorem case7SourceBlock13Enum :
    case7RangeCheck case7RowBlockCheck 13 1 = true :=
  case7BoundedRows_check 13 (by decide +kernel)

private theorem case7SourceBlock13RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry11.2)))) = true := by decide +kernel

theorem case7SourceBlock13RowsPart0Item0 : case7RowOk ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock13KeysPart0Item0 : decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock13RowsPart0Item1 : case7RowOk ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock13KeysPart0Item1 : decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock13RowsPart0Item2 : case7RowOk ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock13KeysPart0Item2 : decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock13RowsPart0Item3 : case7RowOk ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock13KeysPart0Item3 : decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock13RowsPart0 : case7RowsForBlock13Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part0, List.all_cons, List.all_nil, case7SourceBlock13RowsPart0Item0, case7SourceBlock13RowsPart0Item1, case7SourceBlock13RowsPart0Item2, case7SourceBlock13RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart0 :
    case7RowsForBlock13Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart0Item0 (case7BoolAndTrue case7SourceBlock13KeysPart0Item1 (case7BoolAndTrue case7SourceBlock13KeysPart0Item2 (case7BoolAndTrue case7SourceBlock13KeysPart0Item3 rfl))))

theorem case7SourceBlock13RowsPart1Item0 : case7RowOk ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock13KeysPart1Item0 : decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock13RowsPart1Item1 : case7RowOk ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock13KeysPart1Item1 : decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock13RowsPart1Item2 : case7RowOk ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock13KeysPart1Item2 : decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock13RowsPart1Item3 : case7RowOk ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock13KeysPart1Item3 : decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock13RowsPart1 : case7RowsForBlock13Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part1, List.all_cons, List.all_nil, case7SourceBlock13RowsPart1Item0, case7SourceBlock13RowsPart1Item1, case7SourceBlock13RowsPart1Item2, case7SourceBlock13RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart1 :
    case7RowsForBlock13Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart1Item0 (case7BoolAndTrue case7SourceBlock13KeysPart1Item1 (case7BoolAndTrue case7SourceBlock13KeysPart1Item2 (case7BoolAndTrue case7SourceBlock13KeysPart1Item3 rfl))))

private theorem case7SourceBlock13RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry13.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry14.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry15.2))) && (((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry21.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry27.2)))) = true := by decide +kernel

theorem case7SourceBlock13RowsPart2Item0 : case7RowOk ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock13KeysPart2Item0 : decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock13RowsPart2Item1 : case7RowOk ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock13KeysPart2Item1 : decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock13RowsPart2Item2 : case7RowOk ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock13KeysPart2Item2 : decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock13RowsPart2Item3 : case7RowOk ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock13KeysPart2Item3 : decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock13RowsPart2 : case7RowsForBlock13Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part2, List.all_cons, List.all_nil, case7SourceBlock13RowsPart2Item0, case7SourceBlock13RowsPart2Item1, case7SourceBlock13RowsPart2Item2, case7SourceBlock13RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart2 :
    case7RowsForBlock13Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart2Item0 (case7BoolAndTrue case7SourceBlock13KeysPart2Item1 (case7BoolAndTrue case7SourceBlock13KeysPart2Item2 (case7BoolAndTrue case7SourceBlock13KeysPart2Item3 rfl))))

theorem case7SourceBlock13RowsPart3Item0 : case7RowOk ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock13KeysPart3Item0 : decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock13RowsPart3Item1 : case7RowOk ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock13KeysPart3Item1 : decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock13RowsPart3Item2 : case7RowOk ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock13KeysPart3Item2 : decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock13RowsPart3Item3 : case7RowOk ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock13KeysPart3Item3 : decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock13RowsPart3 : case7RowsForBlock13Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part3, List.all_cons, List.all_nil, case7SourceBlock13RowsPart3Item0, case7SourceBlock13RowsPart3Item1, case7SourceBlock13RowsPart3Item2, case7SourceBlock13RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart3 :
    case7RowsForBlock13Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart3Item0 (case7BoolAndTrue case7SourceBlock13KeysPart3Item1 (case7BoolAndTrue case7SourceBlock13KeysPart3Item2 (case7BoolAndTrue case7SourceBlock13KeysPart3Item3 rfl))))

private theorem case7SourceBlock13RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry72.2)))) = true := by decide +kernel

theorem case7SourceBlock13RowsPart4Item0 : case7RowOk ((13,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock13KeysPart4Item0 : decide (((13,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock13RowsPart4Item1 : case7RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock13KeysPart4Item1 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock13RowsPart4Item2 : case7RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock13KeysPart4Item2 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock13RowsPart4Item3 : case7RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock13KeysPart4Item3 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock13RowsPart4 : case7RowsForBlock13Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part4, List.all_cons, List.all_nil, case7SourceBlock13RowsPart4Item0, case7SourceBlock13RowsPart4Item1, case7SourceBlock13RowsPart4Item2, case7SourceBlock13RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart4 :
    case7RowsForBlock13Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart4Item0 (case7BoolAndTrue case7SourceBlock13KeysPart4Item1 (case7BoolAndTrue case7SourceBlock13KeysPart4Item2 (case7BoolAndTrue case7SourceBlock13KeysPart4Item3 rfl))))

theorem case7SourceBlock13RowsPart5Item0 : case7RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock13KeysPart5Item0 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock13RowsPart5Item1 : case7RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock13KeysPart5Item1 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock13RowsPart5Item2 : case7RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock13KeysPart5Item2 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock13RowsPart5Item3 : case7RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock13KeysPart5Item3 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock13RowsPart5 : case7RowsForBlock13Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part5, List.all_cons, List.all_nil, case7SourceBlock13RowsPart5Item0, case7SourceBlock13RowsPart5Item1, case7SourceBlock13RowsPart5Item2, case7SourceBlock13RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart5 :
    case7RowsForBlock13Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart5Item0 (case7BoolAndTrue case7SourceBlock13KeysPart5Item1 (case7BoolAndTrue case7SourceBlock13KeysPart5Item2 (case7BoolAndTrue case7SourceBlock13KeysPart5Item3 rfl))))

private theorem case7SourceBlock13RowsPart6Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry73.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry74.2)) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry75.2) && ((sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 13) case7BEntry78.2)))) = true := by decide +kernel

theorem case7SourceBlock13RowsPart6Item0 : case7RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart6Item0_batch).1).1)
theorem case7SourceBlock13KeysPart6Item0 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock13RowsPart6Item1 : case7RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart6Item0_batch).1).2)
theorem case7SourceBlock13KeysPart6Item1 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock13RowsPart6Item2 : case7RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart6Item0_batch).2).1)
theorem case7SourceBlock13KeysPart6Item2 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock13RowsPart6Item3 : case7RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock13KeysPart6Item3 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock13RowsPart6 : case7RowsForBlock13Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part6, List.all_cons, List.all_nil, case7SourceBlock13RowsPart6Item0, case7SourceBlock13RowsPart6Item1, case7SourceBlock13RowsPart6Item2, case7SourceBlock13RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock13KeysPart6 :
    case7RowsForBlock13Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart6Item0 (case7BoolAndTrue case7SourceBlock13KeysPart6Item1 (case7BoolAndTrue case7SourceBlock13KeysPart6Item2 (case7BoolAndTrue case7SourceBlock13KeysPart6Item3 rfl))))

theorem case7SourceBlock13RowsPart7Item0 : case7RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock13RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock13KeysPart7Item0 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock13RowsPart7 : case7RowsForBlock13Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock13Part7, List.all_cons, List.all_nil, case7SourceBlock13RowsPart7Item0, Bool.true_and]

theorem case7SourceBlock13KeysPart7 :
    case7RowsForBlock13Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true) = true
  exact (case7BoolAndTrue case7SourceBlock13KeysPart7Item0 rfl)

theorem case7SourceBlock13Rows :
    case7RangeCheck case7ActualBlockRowsOK 13 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock13.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock13RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock13RowsPart0 p hp

theorem case7SourceBlock13Keys :
    case7RangeCheck case7ActualBlockKeysOK 13 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock13KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock13KeysPart0 p hp


theorem case7SourceBlock14Enum :
    case7RangeCheck case7RowBlockCheck 14 1 = true :=
  case7BoundedRows_check 14 (by decide +kernel)

private theorem case7SourceBlock14RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry11.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry12.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry13.2)))) = true := by decide +kernel

theorem case7SourceBlock14RowsPart0Item0 : case7RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock14KeysPart0Item0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock14RowsPart0Item1 : case7RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock14KeysPart0Item1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock14RowsPart0Item2 : case7RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock14KeysPart0Item2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock14RowsPart0Item3 : case7RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock14KeysPart0Item3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock14RowsPart0 : case7RowsForBlock14Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part0, List.all_cons, List.all_nil, case7SourceBlock14RowsPart0Item0, case7SourceBlock14RowsPart0Item1, case7SourceBlock14RowsPart0Item2, case7SourceBlock14RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart0 :
    case7RowsForBlock14Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart0Item0 (case7BoolAndTrue case7SourceBlock14KeysPart0Item1 (case7BoolAndTrue case7SourceBlock14KeysPart0Item2 (case7BoolAndTrue case7SourceBlock14KeysPart0Item3 rfl))))

theorem case7SourceBlock14RowsPart1Item0 : case7RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock14KeysPart1Item0 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock14RowsPart1Item1 : case7RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock14KeysPart1Item1 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock14RowsPart1Item2 : case7RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock14KeysPart1Item2 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock14RowsPart1Item3 : case7RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock14KeysPart1Item3 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock14RowsPart1 : case7RowsForBlock14Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part1, List.all_cons, List.all_nil, case7SourceBlock14RowsPart1Item0, case7SourceBlock14RowsPart1Item1, case7SourceBlock14RowsPart1Item2, case7SourceBlock14RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart1 :
    case7RowsForBlock14Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart1Item0 (case7BoolAndTrue case7SourceBlock14KeysPart1Item1 (case7BoolAndTrue case7SourceBlock14KeysPart1Item2 (case7BoolAndTrue case7SourceBlock14KeysPart1Item3 rfl))))

private theorem case7SourceBlock14RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry65.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry67.2))) && (((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry69.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry71.2)))) = true := by decide +kernel

theorem case7SourceBlock14RowsPart2Item0 : case7RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock14KeysPart2Item0 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock14RowsPart2Item1 : case7RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock14KeysPart2Item1 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock14RowsPart2Item2 : case7RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock14KeysPart2Item2 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock14RowsPart2Item3 : case7RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock14KeysPart2Item3 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock14RowsPart2 : case7RowsForBlock14Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part2, List.all_cons, List.all_nil, case7SourceBlock14RowsPart2Item0, case7SourceBlock14RowsPart2Item1, case7SourceBlock14RowsPart2Item2, case7SourceBlock14RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart2 :
    case7RowsForBlock14Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart2Item0 (case7BoolAndTrue case7SourceBlock14KeysPart2Item1 (case7BoolAndTrue case7SourceBlock14KeysPart2Item2 (case7BoolAndTrue case7SourceBlock14KeysPart2Item3 rfl))))

theorem case7SourceBlock14RowsPart3Item0 : case7RowOk ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock14KeysPart3Item0 : decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock14RowsPart3Item1 : case7RowOk ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock14KeysPart3Item1 : decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock14RowsPart3Item2 : case7RowOk ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock14KeysPart3Item2 : decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock14RowsPart3Item3 : case7RowOk ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock14KeysPart3Item3 : decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock14RowsPart3 : case7RowsForBlock14Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part3, List.all_cons, List.all_nil, case7SourceBlock14RowsPart3Item0, case7SourceBlock14RowsPart3Item1, case7SourceBlock14RowsPart3Item2, case7SourceBlock14RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart3 :
    case7RowsForBlock14Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart3Item0 (case7BoolAndTrue case7SourceBlock14KeysPart3Item1 (case7BoolAndTrue case7SourceBlock14KeysPart3Item2 (case7BoolAndTrue case7SourceBlock14KeysPart3Item3 rfl))))

private theorem case7SourceBlock14RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry73.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry75.2))) && (((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry76.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry77.2)) && ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry78.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry79.2)))) = true := by decide +kernel

theorem case7SourceBlock14RowsPart4Item0 : case7RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock14KeysPart4Item0 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock14RowsPart4Item1 : case7RowOk ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock14KeysPart4Item1 : decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock14RowsPart4Item2 : case7RowOk ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock14KeysPart4Item2 : decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock14RowsPart4Item3 : case7RowOk ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock14KeysPart4Item3 : decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock14RowsPart4 : case7RowsForBlock14Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part4, List.all_cons, List.all_nil, case7SourceBlock14RowsPart4Item0, case7SourceBlock14RowsPart4Item1, case7SourceBlock14RowsPart4Item2, case7SourceBlock14RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart4 :
    case7RowsForBlock14Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart4Item0 (case7BoolAndTrue case7SourceBlock14KeysPart4Item1 (case7BoolAndTrue case7SourceBlock14KeysPart4Item2 (case7BoolAndTrue case7SourceBlock14KeysPart4Item3 rfl))))

theorem case7SourceBlock14RowsPart5Item0 : case7RowOk ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock14KeysPart5Item0 : decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock14RowsPart5Item1 : case7RowOk ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock14KeysPart5Item1 : decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock14RowsPart5Item2 : case7RowOk ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock14KeysPart5Item2 : decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock14RowsPart5Item3 : case7RowOk ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock14RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock14KeysPart5Item3 : decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock14RowsPart5 : case7RowsForBlock14Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part5, List.all_cons, List.all_nil, case7SourceBlock14RowsPart5Item0, case7SourceBlock14RowsPart5Item1, case7SourceBlock14RowsPart5Item2, case7SourceBlock14RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock14KeysPart5 :
    case7RowsForBlock14Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart5Item0 (case7BoolAndTrue case7SourceBlock14KeysPart5Item1 (case7BoolAndTrue case7SourceBlock14KeysPart5Item2 (case7BoolAndTrue case7SourceBlock14KeysPart5Item3 rfl))))

private theorem case7SourceBlock14RowsPart6Item0_batch :
    ((sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry80.2) && (sparseRow (case7LookupBlock case7BlockCache 14) case7BEntry86.2)) = true := by decide +kernel

theorem case7SourceBlock14RowsPart6Item0 : case7RowOk ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock14RowsPart6Item0_batch).1)
theorem case7SourceBlock14KeysPart6Item0 : decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock14RowsPart6Item1 : case7RowOk ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split case7SourceBlock14RowsPart6Item0_batch).2)
theorem case7SourceBlock14KeysPart6Item1 : decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((14,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry86 case7BEntryMem86 (by decide))

theorem case7SourceBlock14RowsPart6 : case7RowsForBlock14Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock14Part6, List.all_cons, List.all_nil, case7SourceBlock14RowsPart6Item0, case7SourceBlock14RowsPart6Item1, Bool.true_and]

theorem case7SourceBlock14KeysPart6 :
    case7RowsForBlock14Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((14,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((14,⟨1,1,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)) = true
  exact (case7BoolAndTrue case7SourceBlock14KeysPart6Item0 (case7BoolAndTrue case7SourceBlock14KeysPart6Item1 rfl))

theorem case7SourceBlock14Rows :
    case7RangeCheck case7ActualBlockRowsOK 14 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock14.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock14RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock14RowsPart0 p hp

theorem case7SourceBlock14Keys :
    case7RangeCheck case7ActualBlockKeysOK 14 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock14 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock14KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock14KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
