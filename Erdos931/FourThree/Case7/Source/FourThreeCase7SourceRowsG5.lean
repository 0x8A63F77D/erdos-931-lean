module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowBoolCore
public import Erdos931.FourThree.Case7.Core.FourThreeCase7AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7SourceBlock6Enum :
    case7RangeCheck case7RowBlockCheck 6 1 = true :=
  case7BoundedRows_check 6 (by decide +kernel)

private theorem case7SourceBlock6RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry7.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart0Item0 : case7RowOk ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart0Item0 : decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock6RowsPart0Item1 : case7RowOk ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart0Item1 : decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock6RowsPart0Item2 : case7RowOk ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart0Item2 : decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock6RowsPart0Item3 : case7RowOk ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart0Item3 : decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock6RowsPart0 : case7RowsForBlock6Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part0, List.all_cons, List.all_nil, case7SourceBlock6RowsPart0Item0, case7SourceBlock6RowsPart0Item1, case7SourceBlock6RowsPart0Item2, case7SourceBlock6RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart0 :
    case7RowsForBlock6Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart0Item0 (case7BoolAndTrue case7SourceBlock6KeysPart0Item1 (case7BoolAndTrue case7SourceBlock6KeysPart0Item2 (case7BoolAndTrue case7SourceBlock6KeysPart0Item3 rfl))))

theorem case7SourceBlock6RowsPart1Item0 : case7RowOk ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart1Item0 : decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock6RowsPart1Item1 : case7RowOk ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart1Item1 : decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock6RowsPart1Item2 : case7RowOk ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart1Item2 : decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock6RowsPart1Item3 : case7RowOk ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart1Item3 : decide (((6,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock6RowsPart1 : case7RowsForBlock6Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part1, List.all_cons, List.all_nil, case7SourceBlock6RowsPart1Item0, case7SourceBlock6RowsPart1Item1, case7SourceBlock6RowsPart1Item2, case7SourceBlock6RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart1 :
    case7RowsForBlock6Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart1Item0 (case7BoolAndTrue case7SourceBlock6KeysPart1Item1 (case7BoolAndTrue case7SourceBlock6KeysPart1Item2 (case7BoolAndTrue case7SourceBlock6KeysPart1Item3 rfl))))

private theorem case7SourceBlock6RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry8.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry9.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry12.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry14.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry15.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry16.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart2Item0 : case7RowOk ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart2Item0 : decide (((6,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey) case7BEntry8 case7BEntryMem8 (by decide))

theorem case7SourceBlock6RowsPart2Item1 : case7RowOk ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry9 case7BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart2Item1 : decide (((6,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey) case7BEntry9 case7BEntryMem9 (by decide))

theorem case7SourceBlock6RowsPart2Item2 : case7RowOk ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart2Item2 : decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock6RowsPart2Item3 : case7RowOk ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart2Item3 : decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock6RowsPart2 : case7RowsForBlock6Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part2, List.all_cons, List.all_nil, case7SourceBlock6RowsPart2Item0, case7SourceBlock6RowsPart2Item1, case7SourceBlock6RowsPart2Item2, case7SourceBlock6RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart2 :
    case7RowsForBlock6Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,8,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,9,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart2Item0 (case7BoolAndTrue case7SourceBlock6KeysPart2Item1 (case7BoolAndTrue case7SourceBlock6KeysPart2Item2 (case7BoolAndTrue case7SourceBlock6KeysPart2Item3 rfl))))

theorem case7SourceBlock6RowsPart3Item0 : case7RowOk ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart3Item0 : decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock6RowsPart3Item1 : case7RowOk ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart3Item1 : decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock6RowsPart3Item2 : case7RowOk ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart3Item2 : decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock6RowsPart3Item3 : case7RowOk ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart3Item3 : decide (((6,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock6RowsPart3 : case7RowsForBlock6Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part3, List.all_cons, List.all_nil, case7SourceBlock6RowsPart3Item0, case7SourceBlock6RowsPart3Item1, case7SourceBlock6RowsPart3Item2, case7SourceBlock6RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart3 :
    case7RowsForBlock6Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart3Item0 (case7BoolAndTrue case7SourceBlock6KeysPart3Item1 (case7BoolAndTrue case7SourceBlock6KeysPart3Item2 (case7BoolAndTrue case7SourceBlock6KeysPart3Item3 rfl))))

private theorem case7SourceBlock6RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry17.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry18.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry21.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry23.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry24.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry25.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart4Item0 : case7RowOk ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart4Item0 : decide (((6,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey) case7BEntry17 case7BEntryMem17 (by decide))

theorem case7SourceBlock6RowsPart4Item1 : case7RowOk ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry18 case7BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart4Item1 : decide (((6,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey) case7BEntry18 case7BEntryMem18 (by decide))

theorem case7SourceBlock6RowsPart4Item2 : case7RowOk ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart4Item2 : decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock6RowsPart4Item3 : case7RowOk ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart4Item3 : decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock6RowsPart4 : case7RowsForBlock6Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part4, List.all_cons, List.all_nil, case7SourceBlock6RowsPart4Item0, case7SourceBlock6RowsPart4Item1, case7SourceBlock6RowsPart4Item2, case7SourceBlock6RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart4 :
    case7RowsForBlock6Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,6,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,7,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart4Item0 (case7BoolAndTrue case7SourceBlock6KeysPart4Item1 (case7BoolAndTrue case7SourceBlock6KeysPart4Item2 (case7BoolAndTrue case7SourceBlock6KeysPart4Item3 rfl))))

theorem case7SourceBlock6RowsPart5Item0 : case7RowOk ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart5Item0 : decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock6RowsPart5Item1 : case7RowOk ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart5Item1 : decide (((6,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock6RowsPart5Item2 : case7RowOk ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart5Item2 : decide (((6,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey) case7BEntry24 case7BEntryMem24 (by decide))

theorem case7SourceBlock6RowsPart5Item3 : case7RowOk ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry25 case7BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart5Item3 : decide (((6,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey) case7BEntry25 case7BEntryMem25 (by decide))

theorem case7SourceBlock6RowsPart5 : case7RowsForBlock6Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part5, List.all_cons, List.all_nil, case7SourceBlock6RowsPart5Item0, case7SourceBlock6RowsPart5Item1, case7SourceBlock6RowsPart5Item2, case7SourceBlock6RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart5 :
    case7RowsForBlock6Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,4,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart5Item0 (case7BoolAndTrue case7SourceBlock6KeysPart5Item1 (case7BoolAndTrue case7SourceBlock6KeysPart5Item2 (case7BoolAndTrue case7SourceBlock6KeysPart5Item3 rfl))))

private theorem case7SourceBlock6RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry27.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry28.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry29.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry30.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry32.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry33.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry37.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart6Item0 : case7RowOk ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart6Item0 : decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock6RowsPart6Item1 : case7RowOk ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart6Item1 : decide (((6,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock6RowsPart6Item2 : case7RowOk ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart6Item2 : decide (((6,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey) case7BEntry29 case7BEntryMem29 (by decide))

theorem case7SourceBlock6RowsPart6Item3 : case7RowOk ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry30 case7BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart6Item3 : decide (((6,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey) case7BEntry30 case7BEntryMem30 (by decide))

theorem case7SourceBlock6RowsPart6 : case7RowsForBlock6Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part6, List.all_cons, List.all_nil, case7SourceBlock6RowsPart6Item0, case7SourceBlock6RowsPart6Item1, case7SourceBlock6RowsPart6Item2, case7SourceBlock6RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart6 :
    case7RowsForBlock6Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart6Item0 (case7BoolAndTrue case7SourceBlock6KeysPart6Item1 (case7BoolAndTrue case7SourceBlock6KeysPart6Item2 (case7BoolAndTrue case7SourceBlock6KeysPart6Item3 rfl))))

theorem case7SourceBlock6RowsPart7Item0 : case7RowOk ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart7Item0 : decide (((6,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey) case7BEntry32 case7BEntryMem32 (by decide))

theorem case7SourceBlock6RowsPart7Item1 : case7RowOk ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry33 case7BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart7Item1 : decide (((6,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey) case7BEntry33 case7BEntryMem33 (by decide))

theorem case7SourceBlock6RowsPart7Item2 : case7RowOk ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart7Item2 : decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock6RowsPart7Item3 : case7RowOk ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart7Item3 : decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock6RowsPart7 : case7RowsForBlock6Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part7, List.all_cons, List.all_nil, case7SourceBlock6RowsPart7Item0, case7SourceBlock6RowsPart7Item1, case7SourceBlock6RowsPart7Item2, case7SourceBlock6RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart7 :
    case7RowsForBlock6Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,4⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart7Item0 (case7BoolAndTrue case7SourceBlock6KeysPart7Item1 (case7BoolAndTrue case7SourceBlock6KeysPart7Item2 (case7BoolAndTrue case7SourceBlock6KeysPart7Item3 rfl))))

private theorem case7SourceBlock6RowsPart8Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry38.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry39.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry40.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry41.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry43.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry44.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry45.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry46.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart8Item0 : case7RowOk ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart8Item0 : decide (((6,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey) case7BEntry38 case7BEntryMem38 (by decide))

theorem case7SourceBlock6RowsPart8Item1 : case7RowOk ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart8Item1 : decide (((6,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey) case7BEntry39 case7BEntryMem39 (by decide))

theorem case7SourceBlock6RowsPart8Item2 : case7RowOk ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart8Item2 : decide (((6,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey) case7BEntry40 case7BEntryMem40 (by decide))

theorem case7SourceBlock6RowsPart8Item3 : case7RowOk ((6,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry41 case7BEntryMem41
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart8Item3 : decide (((6,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey) case7BEntry41 case7BEntryMem41 (by decide))

theorem case7SourceBlock6RowsPart8 : case7RowsForBlock6Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part8, List.all_cons, List.all_nil, case7SourceBlock6RowsPart8Item0, case7SourceBlock6RowsPart8Item1, case7SourceBlock6RowsPart8Item2, case7SourceBlock6RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart8 :
    case7RowsForBlock6Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart8Item0 (case7BoolAndTrue case7SourceBlock6KeysPart8Item1 (case7BoolAndTrue case7SourceBlock6KeysPart8Item2 (case7BoolAndTrue case7SourceBlock6KeysPart8Item3 rfl))))

theorem case7SourceBlock6RowsPart9Item0 : case7RowOk ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart9Item0 : decide (((6,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey) case7BEntry43 case7BEntryMem43 (by decide))

theorem case7SourceBlock6RowsPart9Item1 : case7RowOk ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart9Item1 : decide (((6,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey) case7BEntry44 case7BEntryMem44 (by decide))

theorem case7SourceBlock6RowsPart9Item2 : case7RowOk ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart9Item2 : decide (((6,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey) case7BEntry45 case7BEntryMem45 (by decide))

theorem case7SourceBlock6RowsPart9Item3 : case7RowOk ((6,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry46 case7BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart9Item3 : decide (((6,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey) case7BEntry46 case7BEntryMem46 (by decide))

theorem case7SourceBlock6RowsPart9 : case7RowsForBlock6Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part9, List.all_cons, List.all_nil, case7SourceBlock6RowsPart9Item0, case7SourceBlock6RowsPart9Item1, case7SourceBlock6RowsPart9Item2, case7SourceBlock6RowsPart9Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart9 :
    case7RowsForBlock6Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart9Item0 (case7BoolAndTrue case7SourceBlock6KeysPart9Item1 (case7BoolAndTrue case7SourceBlock6KeysPart9Item2 (case7BoolAndTrue case7SourceBlock6KeysPart9Item3 rfl))))

private theorem case7SourceBlock6RowsPart10Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry48.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry49.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry52.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry53.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry56.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry57.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry58.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry61.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart10Item0 : case7RowOk ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart10Item0 : decide (((6,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey) case7BEntry48 case7BEntryMem48 (by decide))

theorem case7SourceBlock6RowsPart10Item1 : case7RowOk ((6,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry49 case7BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart10Item1 : decide (((6,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey) case7BEntry49 case7BEntryMem49 (by decide))

theorem case7SourceBlock6RowsPart10Item2 : case7RowOk ((6,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart10Item2 : decide (((6,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey) case7BEntry52 case7BEntryMem52 (by decide))

theorem case7SourceBlock6RowsPart10Item3 : case7RowOk ((6,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry53 case7BEntryMem53
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart10Item3 : decide (((6,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey) case7BEntry53 case7BEntryMem53 (by decide))

theorem case7SourceBlock6RowsPart10 : case7RowsForBlock6Part10.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part10, List.all_cons, List.all_nil, case7SourceBlock6RowsPart10Item0, case7SourceBlock6RowsPart10Item1, case7SourceBlock6RowsPart10Item2, case7SourceBlock6RowsPart10Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart10 :
    case7RowsForBlock6Part10.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,3,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,1,3,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart10Item0 (case7BoolAndTrue case7SourceBlock6KeysPart10Item1 (case7BoolAndTrue case7SourceBlock6KeysPart10Item2 (case7BoolAndTrue case7SourceBlock6KeysPart10Item3 rfl))))

theorem case7SourceBlock6RowsPart11Item0 : case7RowOk ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart11Item0 : decide (((6,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock6RowsPart11Item1 : case7RowOk ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart11Item1 : decide (((6,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry57 case7BEntryMem57 (by decide))

theorem case7SourceBlock6RowsPart11Item2 : case7RowOk ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart11Item2 : decide (((6,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry58 case7BEntryMem58 (by decide))

theorem case7SourceBlock6RowsPart11Item3 : case7RowOk ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart10Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart11Item3 : decide (((6,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry61 case7BEntryMem61 (by decide))

theorem case7SourceBlock6RowsPart11 : case7RowsForBlock6Part11.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part11, List.all_cons, List.all_nil, case7SourceBlock6RowsPart11Item0, case7SourceBlock6RowsPart11Item1, case7SourceBlock6RowsPart11Item2, case7SourceBlock6RowsPart11Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart11 :
    case7RowsForBlock6Part11.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart11Item0 (case7BoolAndTrue case7SourceBlock6KeysPart11Item1 (case7BoolAndTrue case7SourceBlock6KeysPart11Item2 (case7BoolAndTrue case7SourceBlock6KeysPart11Item3 rfl))))

private theorem case7SourceBlock6RowsPart12Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry65.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry66.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry67.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry68.2))) && (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry69.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry70.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart12Item0 : case7RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).1).1).1)
theorem case7SourceBlock6KeysPart12Item0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock6RowsPart12Item1 : case7RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).1).1).2)
theorem case7SourceBlock6KeysPart12Item1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock6RowsPart12Item2 : case7RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).1).2).1)
theorem case7SourceBlock6KeysPart12Item2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock6RowsPart12Item3 : case7RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).1).2).2)
theorem case7SourceBlock6KeysPart12Item3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock6RowsPart12 : case7RowsForBlock6Part12.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part12, List.all_cons, List.all_nil, case7SourceBlock6RowsPart12Item0, case7SourceBlock6RowsPart12Item1, case7SourceBlock6RowsPart12Item2, case7SourceBlock6RowsPart12Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart12 :
    case7RowsForBlock6Part12.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart12Item0 (case7BoolAndTrue case7SourceBlock6KeysPart12Item1 (case7BoolAndTrue case7SourceBlock6KeysPart12Item2 (case7BoolAndTrue case7SourceBlock6KeysPart12Item3 rfl))))

theorem case7SourceBlock6RowsPart13Item0 : case7RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).2).1).1)
theorem case7SourceBlock6KeysPart13Item0 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock6RowsPart13Item1 : case7RowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).2).1).2)
theorem case7SourceBlock6KeysPart13Item1 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock6RowsPart13Item2 : case7RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).2).2).1)
theorem case7SourceBlock6KeysPart13Item2 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock6RowsPart13Item3 : case7RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart12Item0_batch).2).2).2)
theorem case7SourceBlock6KeysPart13Item3 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock6RowsPart13 : case7RowsForBlock6Part13.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part13, List.all_cons, List.all_nil, case7SourceBlock6RowsPart13Item0, case7SourceBlock6RowsPart13Item1, case7SourceBlock6RowsPart13Item2, case7SourceBlock6RowsPart13Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart13 :
    case7RowsForBlock6Part13.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart13Item0 (case7BoolAndTrue case7SourceBlock6KeysPart13Item1 (case7BoolAndTrue case7SourceBlock6KeysPart13Item2 (case7BoolAndTrue case7SourceBlock6KeysPart13Item3 rfl))))

private theorem case7SourceBlock6RowsPart14Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry74.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry75.2)) && ((sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 6) case7BEntry78.2))) = true := by decide +kernel

theorem case7SourceBlock6RowsPart14Item0 : case7RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart14Item0_batch).1).1)
theorem case7SourceBlock6KeysPart14Item0 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock6RowsPart14Item1 : case7RowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart14Item0_batch).1).2)
theorem case7SourceBlock6KeysPart14Item1 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock6RowsPart14Item2 : case7RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart14Item0_batch).2).1)
theorem case7SourceBlock6KeysPart14Item2 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock6RowsPart14Item3 : case7RowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock6RowsPart14Item0_batch).2).2)
theorem case7SourceBlock6KeysPart14Item3 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock6RowsPart14 : case7RowsForBlock6Part14.all case7RowOk = true := by
  simp only [case7RowsForBlock6Part14, List.all_cons, List.all_nil, case7SourceBlock6RowsPart14Item0, case7SourceBlock6RowsPart14Item1, case7SourceBlock6RowsPart14Item2, case7SourceBlock6RowsPart14Item3, Bool.true_and]

theorem case7SourceBlock6KeysPart14 :
    case7RowsForBlock6Part14.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock6KeysPart14Item0 (case7BoolAndTrue case7SourceBlock6KeysPart14Item1 (case7BoolAndTrue case7SourceBlock6KeysPart14Item2 (case7BoolAndTrue case7SourceBlock6KeysPart14Item3 rfl))))

theorem case7SourceBlock6Rows :
    case7RangeCheck case7ActualBlockRowsOK 6 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock6.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock6RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock6RowsPart0 p hp

theorem case7SourceBlock6Keys :
    case7RangeCheck case7ActualBlockKeysOK 6 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock6KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock6KeysPart0 p hp


theorem case7SourceBlock7Enum :
    case7RangeCheck case7RowBlockCheck 7 1 = true :=
  case7BoundedRows_check 7 (by decide +kernel)

private theorem case7SourceBlock7RowsPart0Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry0.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry1.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry2.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry3.2))) && (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry4.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry5.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry6.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry7.2)))) = true := by decide +kernel

theorem case7SourceBlock7RowsPart0Item0 : case7RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).1).1).1)
theorem case7SourceBlock7KeysPart0Item0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry0 case7BEntryMem0 (by decide))

theorem case7SourceBlock7RowsPart0Item1 : case7RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).1).1).2)
theorem case7SourceBlock7KeysPart0Item1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry1 case7BEntryMem1 (by decide))

theorem case7SourceBlock7RowsPart0Item2 : case7RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).1).2).1)
theorem case7SourceBlock7KeysPart0Item2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry2 case7BEntryMem2 (by decide))

theorem case7SourceBlock7RowsPart0Item3 : case7RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).1).2).2)
theorem case7SourceBlock7KeysPart0Item3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry3 case7BEntryMem3 (by decide))

theorem case7SourceBlock7RowsPart0 : case7RowsForBlock7Part0.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part0, List.all_cons, List.all_nil, case7SourceBlock7RowsPart0Item0, case7SourceBlock7RowsPart0Item1, case7SourceBlock7RowsPart0Item2, case7SourceBlock7RowsPart0Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart0 :
    case7RowsForBlock7Part0.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart0Item0 (case7BoolAndTrue case7SourceBlock7KeysPart0Item1 (case7BoolAndTrue case7SourceBlock7KeysPart0Item2 (case7BoolAndTrue case7SourceBlock7KeysPart0Item3 rfl))))

theorem case7SourceBlock7RowsPart1Item0 : case7RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).2).1).1)
theorem case7SourceBlock7KeysPart1Item0 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry4 case7BEntryMem4 (by decide))

theorem case7SourceBlock7RowsPart1Item1 : case7RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).2).1).2)
theorem case7SourceBlock7KeysPart1Item1 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry5 case7BEntryMem5 (by decide))

theorem case7SourceBlock7RowsPart1Item2 : case7RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).2).2).1)
theorem case7SourceBlock7KeysPart1Item2 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry6 case7BEntryMem6 (by decide))

theorem case7SourceBlock7RowsPart1Item3 : case7RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart0Item0_batch).2).2).2)
theorem case7SourceBlock7KeysPart1Item3 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey) case7BEntry7 case7BEntryMem7 (by decide))

theorem case7SourceBlock7RowsPart1 : case7RowsForBlock7Part1.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part1, List.all_cons, List.all_nil, case7SourceBlock7RowsPart1Item0, case7SourceBlock7RowsPart1Item1, case7SourceBlock7RowsPart1Item2, case7SourceBlock7RowsPart1Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart1 :
    case7RowsForBlock7Part1.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart1Item0 (case7BoolAndTrue case7SourceBlock7KeysPart1Item1 (case7BoolAndTrue case7SourceBlock7KeysPart1Item2 (case7BoolAndTrue case7SourceBlock7KeysPart1Item3 rfl))))

private theorem case7SourceBlock7RowsPart2Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry11.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry12.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry13.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry14.2))) && (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry15.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry16.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry20.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry21.2)))) = true := by decide +kernel

theorem case7SourceBlock7RowsPart2Item0 : case7RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).1).1).1)
theorem case7SourceBlock7KeysPart2Item0 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry11 case7BEntryMem11 (by decide))

theorem case7SourceBlock7RowsPart2Item1 : case7RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).1).1).2)
theorem case7SourceBlock7KeysPart2Item1 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry12 case7BEntryMem12 (by decide))

theorem case7SourceBlock7RowsPart2Item2 : case7RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).1).2).1)
theorem case7SourceBlock7KeysPart2Item2 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry13 case7BEntryMem13 (by decide))

theorem case7SourceBlock7RowsPart2Item3 : case7RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).1).2).2)
theorem case7SourceBlock7KeysPart2Item3 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry14 case7BEntryMem14 (by decide))

theorem case7SourceBlock7RowsPart2 : case7RowsForBlock7Part2.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part2, List.all_cons, List.all_nil, case7SourceBlock7RowsPart2Item0, case7SourceBlock7RowsPart2Item1, case7SourceBlock7RowsPart2Item2, case7SourceBlock7RowsPart2Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart2 :
    case7RowsForBlock7Part2.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart2Item0 (case7BoolAndTrue case7SourceBlock7KeysPart2Item1 (case7BoolAndTrue case7SourceBlock7KeysPart2Item2 (case7BoolAndTrue case7SourceBlock7KeysPart2Item3 rfl))))

theorem case7SourceBlock7RowsPart3Item0 : case7RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).2).1).1)
theorem case7SourceBlock7KeysPart3Item0 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry15 case7BEntryMem15 (by decide))

theorem case7SourceBlock7RowsPart3Item1 : case7RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).2).1).2)
theorem case7SourceBlock7KeysPart3Item1 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey) case7BEntry16 case7BEntryMem16 (by decide))

theorem case7SourceBlock7RowsPart3Item2 : case7RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).2).2).1)
theorem case7SourceBlock7KeysPart3Item2 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry20 case7BEntryMem20 (by decide))

theorem case7SourceBlock7RowsPart3Item3 : case7RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart2Item0_batch).2).2).2)
theorem case7SourceBlock7KeysPart3Item3 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry21 case7BEntryMem21 (by decide))

theorem case7SourceBlock7RowsPart3 : case7RowsForBlock7Part3.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part3, List.all_cons, List.all_nil, case7SourceBlock7RowsPart3Item0, case7SourceBlock7RowsPart3Item1, case7SourceBlock7RowsPart3Item2, case7SourceBlock7RowsPart3Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart3 :
    case7RowsForBlock7Part3.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart3Item0 (case7BoolAndTrue case7SourceBlock7KeysPart3Item1 (case7BoolAndTrue case7SourceBlock7KeysPart3Item2 (case7BoolAndTrue case7SourceBlock7KeysPart3Item3 rfl))))

private theorem case7SourceBlock7RowsPart4Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry22.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry23.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry27.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry28.2))) && (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry36.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry37.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry56.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry65.2)))) = true := by decide +kernel

theorem case7SourceBlock7RowsPart4Item0 : case7RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).1).1).1)
theorem case7SourceBlock7KeysPart4Item0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry22 case7BEntryMem22 (by decide))

theorem case7SourceBlock7RowsPart4Item1 : case7RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).1).1).2)
theorem case7SourceBlock7KeysPart4Item1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey) case7BEntry23 case7BEntryMem23 (by decide))

theorem case7SourceBlock7RowsPart4Item2 : case7RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).1).2).1)
theorem case7SourceBlock7KeysPart4Item2 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry27 case7BEntryMem27 (by decide))

theorem case7SourceBlock7RowsPart4Item3 : case7RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).1).2).2)
theorem case7SourceBlock7KeysPart4Item3 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey) case7BEntry28 case7BEntryMem28 (by decide))

theorem case7SourceBlock7RowsPart4 : case7RowsForBlock7Part4.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part4, List.all_cons, List.all_nil, case7SourceBlock7RowsPart4Item0, case7SourceBlock7RowsPart4Item1, case7SourceBlock7RowsPart4Item2, case7SourceBlock7RowsPart4Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart4 :
    case7RowsForBlock7Part4.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart4Item0 (case7BoolAndTrue case7SourceBlock7KeysPart4Item1 (case7BoolAndTrue case7SourceBlock7KeysPart4Item2 (case7BoolAndTrue case7SourceBlock7KeysPart4Item3 rfl))))

theorem case7SourceBlock7RowsPart5Item0 : case7RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).2).1).1)
theorem case7SourceBlock7KeysPart5Item0 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey) case7BEntry36 case7BEntryMem36 (by decide))

theorem case7SourceBlock7RowsPart5Item1 : case7RowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).2).1).2)
theorem case7SourceBlock7KeysPart5Item1 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey) case7BEntry37 case7BEntryMem37 (by decide))

theorem case7SourceBlock7RowsPart5Item2 : case7RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).2).2).1)
theorem case7SourceBlock7KeysPart5Item2 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry56 case7BEntryMem56 (by decide))

theorem case7SourceBlock7RowsPart5Item3 : case7RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart4Item0_batch).2).2).2)
theorem case7SourceBlock7KeysPart5Item3 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey) case7BEntry65 case7BEntryMem65 (by decide))

theorem case7SourceBlock7RowsPart5 : case7RowsForBlock7Part5.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part5, List.all_cons, List.all_nil, case7SourceBlock7RowsPart5Item0, case7SourceBlock7RowsPart5Item1, case7SourceBlock7RowsPart5Item2, case7SourceBlock7RowsPart5Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart5 :
    case7RowsForBlock7Part5.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart5Item0 (case7BoolAndTrue case7SourceBlock7KeysPart5Item1 (case7BoolAndTrue case7SourceBlock7KeysPart5Item2 (case7BoolAndTrue case7SourceBlock7KeysPart5Item3 rfl))))

private theorem case7SourceBlock7RowsPart6Item0_batch :
    ((((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry66.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry67.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry68.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry69.2))) && (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry70.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry71.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry72.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry73.2)))) = true := by decide +kernel

theorem case7SourceBlock7RowsPart6Item0 : case7RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).1).1).1)
theorem case7SourceBlock7KeysPart6Item0 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey) case7BEntry66 case7BEntryMem66 (by decide))

theorem case7SourceBlock7RowsPart6Item1 : case7RowOk ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).1).1).2)
theorem case7SourceBlock7KeysPart6Item1 : decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey) case7BEntry67 case7BEntryMem67 (by decide))

theorem case7SourceBlock7RowsPart6Item2 : case7RowOk ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).1).2).1)
theorem case7SourceBlock7KeysPart6Item2 : decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey) case7BEntry68 case7BEntryMem68 (by decide))

theorem case7SourceBlock7RowsPart6Item3 : case7RowOk ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).1).2).2)
theorem case7SourceBlock7KeysPart6Item3 : decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey) case7BEntry69 case7BEntryMem69 (by decide))

theorem case7SourceBlock7RowsPart6 : case7RowsForBlock7Part6.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part6, List.all_cons, List.all_nil, case7SourceBlock7RowsPart6Item0, case7SourceBlock7RowsPart6Item1, case7SourceBlock7RowsPart6Item2, case7SourceBlock7RowsPart6Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart6 :
    case7RowsForBlock7Part6.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart6Item0 (case7BoolAndTrue case7SourceBlock7KeysPart6Item1 (case7BoolAndTrue case7SourceBlock7KeysPart6Item2 (case7BoolAndTrue case7SourceBlock7KeysPart6Item3 rfl))))

theorem case7SourceBlock7RowsPart7Item0 : case7RowOk ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).2).1).1)
theorem case7SourceBlock7KeysPart7Item0 : decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey) case7BEntry70 case7BEntryMem70 (by decide))

theorem case7SourceBlock7RowsPart7Item1 : case7RowOk ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).2).1).2)
theorem case7SourceBlock7KeysPart7Item1 : decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey) case7BEntry71 case7BEntryMem71 (by decide))

theorem case7SourceBlock7RowsPart7Item2 : case7RowOk ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).2).2).1)
theorem case7SourceBlock7KeysPart7Item2 : decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey) case7BEntry72 case7BEntryMem72 (by decide))

theorem case7SourceBlock7RowsPart7Item3 : case7RowOk ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart6Item0_batch).2).2).2)
theorem case7SourceBlock7KeysPart7Item3 : decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey) case7BEntry73 case7BEntryMem73 (by decide))

theorem case7SourceBlock7RowsPart7 : case7RowsForBlock7Part7.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part7, List.all_cons, List.all_nil, case7SourceBlock7RowsPart7Item0, case7SourceBlock7RowsPart7Item1, case7SourceBlock7RowsPart7Item2, case7SourceBlock7RowsPart7Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart7 :
    case7RowsForBlock7Part7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart7Item0 (case7BoolAndTrue case7SourceBlock7KeysPart7Item1 (case7BoolAndTrue case7SourceBlock7KeysPart7Item2 (case7BoolAndTrue case7SourceBlock7KeysPart7Item3 rfl))))

private theorem case7SourceBlock7RowsPart8Item0_batch :
    (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry74.2) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry75.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry76.2))) && (((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry77.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry78.2)) && ((sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry79.2) && (sparseRow (case7LookupBlock case7BlockCache 7) case7BEntry80.2)))) = true := by decide +kernel

theorem case7SourceBlock7RowsPart8Item0 : case7RowOk ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).1).1)
theorem case7SourceBlock7KeysPart8Item0 : decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey) case7BEntry74 case7BEntryMem74 (by decide))

theorem case7SourceBlock7RowsPart8Item1 : case7RowOk ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).1).2).1)
theorem case7SourceBlock7KeysPart8Item1 : decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey) case7BEntry75 case7BEntryMem75 (by decide))

theorem case7SourceBlock7RowsPart8Item2 : case7RowOk ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).1).2).2)
theorem case7SourceBlock7KeysPart8Item2 : decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey) case7BEntry76 case7BEntryMem76 (by decide))

theorem case7SourceBlock7RowsPart8Item3 : case7RowOk ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).2).1).1)
theorem case7SourceBlock7KeysPart8Item3 : decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey) case7BEntry77 case7BEntryMem77 (by decide))

theorem case7SourceBlock7RowsPart8 : case7RowsForBlock7Part8.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part8, List.all_cons, List.all_nil, case7SourceBlock7RowsPart8Item0, case7SourceBlock7RowsPart8Item1, case7SourceBlock7RowsPart8Item2, case7SourceBlock7RowsPart8Item3, Bool.true_and]

theorem case7SourceBlock7KeysPart8 :
    case7RowsForBlock7Part8.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true)))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart8Item0 (case7BoolAndTrue case7SourceBlock7KeysPart8Item1 (case7BoolAndTrue case7SourceBlock7KeysPart8Item2 (case7BoolAndTrue case7SourceBlock7KeysPart8Item3 rfl))))

theorem case7SourceBlock7RowsPart9Item0 : case7RowOk ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).2).1).2)
theorem case7SourceBlock7KeysPart9Item0 : decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey) case7BEntry78 case7BEntryMem78 (by decide))

theorem case7SourceBlock7RowsPart9Item1 : case7RowOk ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).2).2).1)
theorem case7SourceBlock7KeysPart9Item1 : decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey) case7BEntry79 case7BEntryMem79 (by decide))

theorem case7SourceBlock7RowsPart9Item2 : case7RowOk ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) = true :=
  case7RowOK_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case7SourceBlock7RowsPart8Item0_batch).2).2).2)
theorem case7SourceBlock7KeysPart9Item2 : decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) = true :=
  decide_eq_true (case7RowKeyMem_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey) case7BEntry80 case7BEntryMem80 (by decide))

theorem case7SourceBlock7RowsPart9 : case7RowsForBlock7Part9.all case7RowOk = true := by
  simp only [case7RowsForBlock7Part9, List.all_cons, List.all_nil, case7SourceBlock7RowsPart9Item0, case7SourceBlock7RowsPart9Item1, case7SourceBlock7RowsPart9Item2, Bool.true_and]

theorem case7SourceBlock7KeysPart9 :
    case7RowsForBlock7Part9.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case7RowKey).2 ∈ case7BTable.map Prod.fst) && true))) = true
  exact (case7BoolAndTrue case7SourceBlock7KeysPart9Item0 (case7BoolAndTrue case7SourceBlock7KeysPart9Item1 (case7BoolAndTrue case7SourceBlock7KeysPart9Item2 rfl)))

theorem case7SourceBlock7Rows :
    case7RangeCheck case7ActualBlockRowsOK 7 1 = true := by
  apply case7RangeCheck_one
  change (case7RowsForBlock7.all case7RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock7RowsPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock7RowsPart0 p hp

theorem case7SourceBlock7Keys :
    case7RangeCheck case7ActualBlockKeysOK 7 1 = true := by
  apply case7RangeCheck_one
  change case7RowsForBlock7.all (fun p => decide (p.2 ∈ case7BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case7RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case7SourceBlock7KeysPart1 p hPart1
  exact List.all_eq_true.mp case7SourceBlock7KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
