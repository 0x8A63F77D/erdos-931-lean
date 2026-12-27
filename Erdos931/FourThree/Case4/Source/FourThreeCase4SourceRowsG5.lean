module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock6Enum :
    case4RangeCheck case4RowBlockCheck 6 1 = true :=
  case4BoundedRows_check 6 (by decide +kernel)

private theorem case4SourceBlock6RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart0Item0 : case4RowOk ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart0Item0 : decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock6RowsPart0Item1 : case4RowOk ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart0Item1 : decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock6RowsPart0Item2 : case4RowOk ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart0Item2 : decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock6RowsPart0Item3 : case4RowOk ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart0Item3 : decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock6RowsPart0 : case4RowsForBlock6Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part0, List.all_cons, List.all_nil, case4SourceBlock6RowsPart0Item0, case4SourceBlock6RowsPart0Item1, case4SourceBlock6RowsPart0Item2, case4SourceBlock6RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart0 :
    case4RowsForBlock6Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart0Item0 (case4BoolAndTrue case4SourceBlock6KeysPart0Item1 (case4BoolAndTrue case4SourceBlock6KeysPart0Item2 (case4BoolAndTrue case4SourceBlock6KeysPart0Item3 rfl))))

theorem case4SourceBlock6RowsPart1Item0 : case4RowOk ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart1Item0 : decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock6RowsPart1Item1 : case4RowOk ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart1Item1 : decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock6RowsPart1Item2 : case4RowOk ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart1Item2 : decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock6RowsPart1Item3 : case4RowOk ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart1Item3 : decide (((6,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock6RowsPart1 : case4RowsForBlock6Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part1, List.all_cons, List.all_nil, case4SourceBlock6RowsPart1Item0, case4SourceBlock6RowsPart1Item1, case4SourceBlock6RowsPart1Item2, case4SourceBlock6RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart1 :
    case4RowsForBlock6Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart1Item0 (case4BoolAndTrue case4SourceBlock6KeysPart1Item1 (case4BoolAndTrue case4SourceBlock6KeysPart1Item2 (case4BoolAndTrue case4SourceBlock6KeysPart1Item3 rfl))))

private theorem case4SourceBlock6RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry8.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry9.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry12.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry13.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry14.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry15.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry16.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart2Item0 : case4RowOk ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart2Item0 : decide (((6,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey) case4BEntry8 case4BEntryMem8 (by decide))

theorem case4SourceBlock6RowsPart2Item1 : case4RowOk ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry9 case4BEntryMem9
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart2Item1 : decide (((6,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey) case4BEntry9 case4BEntryMem9 (by decide))

theorem case4SourceBlock6RowsPart2Item2 : case4RowOk ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart2Item2 : decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock6RowsPart2Item3 : case4RowOk ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart2Item3 : decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock6RowsPart2 : case4RowsForBlock6Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part2, List.all_cons, List.all_nil, case4SourceBlock6RowsPart2Item0, case4SourceBlock6RowsPart2Item1, case4SourceBlock6RowsPart2Item2, case4SourceBlock6RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart2 :
    case4RowsForBlock6Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,8,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,9,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart2Item0 (case4BoolAndTrue case4SourceBlock6KeysPart2Item1 (case4BoolAndTrue case4SourceBlock6KeysPart2Item2 (case4BoolAndTrue case4SourceBlock6KeysPart2Item3 rfl))))

theorem case4SourceBlock6RowsPart3Item0 : case4RowOk ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart3Item0 : decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock6RowsPart3Item1 : case4RowOk ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart3Item1 : decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock6RowsPart3Item2 : case4RowOk ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart3Item2 : decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock6RowsPart3Item3 : case4RowOk ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart3Item3 : decide (((6,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock6RowsPart3 : case4RowsForBlock6Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part3, List.all_cons, List.all_nil, case4SourceBlock6RowsPart3Item0, case4SourceBlock6RowsPart3Item1, case4SourceBlock6RowsPart3Item2, case4SourceBlock6RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart3 :
    case4RowsForBlock6Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart3Item0 (case4BoolAndTrue case4SourceBlock6KeysPart3Item1 (case4BoolAndTrue case4SourceBlock6KeysPart3Item2 (case4BoolAndTrue case4SourceBlock6KeysPart3Item3 rfl))))

private theorem case4SourceBlock6RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry17.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry18.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry21.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry23.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry24.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry25.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart4Item0 : case4RowOk ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart4Item0 : decide (((6,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey) case4BEntry17 case4BEntryMem17 (by decide))

theorem case4SourceBlock6RowsPart4Item1 : case4RowOk ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry18 case4BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart4Item1 : decide (((6,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey) case4BEntry18 case4BEntryMem18 (by decide))

theorem case4SourceBlock6RowsPart4Item2 : case4RowOk ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart4Item2 : decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock6RowsPart4Item3 : case4RowOk ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart4Item3 : decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock6RowsPart4 : case4RowsForBlock6Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part4, List.all_cons, List.all_nil, case4SourceBlock6RowsPart4Item0, case4SourceBlock6RowsPart4Item1, case4SourceBlock6RowsPart4Item2, case4SourceBlock6RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart4 :
    case4RowsForBlock6Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,6,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,7,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart4Item0 (case4BoolAndTrue case4SourceBlock6KeysPart4Item1 (case4BoolAndTrue case4SourceBlock6KeysPart4Item2 (case4BoolAndTrue case4SourceBlock6KeysPart4Item3 rfl))))

theorem case4SourceBlock6RowsPart5Item0 : case4RowOk ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart5Item0 : decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock6RowsPart5Item1 : case4RowOk ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart5Item1 : decide (((6,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock6RowsPart5Item2 : case4RowOk ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart5Item2 : decide (((6,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey) case4BEntry24 case4BEntryMem24 (by decide))

theorem case4SourceBlock6RowsPart5Item3 : case4RowOk ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry25 case4BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart5Item3 : decide (((6,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey) case4BEntry25 case4BEntryMem25 (by decide))

theorem case4SourceBlock6RowsPart5 : case4RowsForBlock6Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part5, List.all_cons, List.all_nil, case4SourceBlock6RowsPart5Item0, case4SourceBlock6RowsPart5Item1, case4SourceBlock6RowsPart5Item2, case4SourceBlock6RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart5 :
    case4RowsForBlock6Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,4,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart5Item0 (case4BoolAndTrue case4SourceBlock6KeysPart5Item1 (case4BoolAndTrue case4SourceBlock6KeysPart5Item2 (case4BoolAndTrue case4SourceBlock6KeysPart5Item3 rfl))))

private theorem case4SourceBlock6RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry27.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry28.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry29.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry30.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry32.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry33.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry36.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry37.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart6Item0 : case4RowOk ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart6Item0 : decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock6RowsPart6Item1 : case4RowOk ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart6Item1 : decide (((6,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock6RowsPart6Item2 : case4RowOk ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart6Item2 : decide (((6,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey) case4BEntry29 case4BEntryMem29 (by decide))

theorem case4SourceBlock6RowsPart6Item3 : case4RowOk ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry30 case4BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart6Item3 : decide (((6,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey) case4BEntry30 case4BEntryMem30 (by decide))

theorem case4SourceBlock6RowsPart6 : case4RowsForBlock6Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part6, List.all_cons, List.all_nil, case4SourceBlock6RowsPart6Item0, case4SourceBlock6RowsPart6Item1, case4SourceBlock6RowsPart6Item2, case4SourceBlock6RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart6 :
    case4RowsForBlock6Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart6Item0 (case4BoolAndTrue case4SourceBlock6KeysPart6Item1 (case4BoolAndTrue case4SourceBlock6KeysPart6Item2 (case4BoolAndTrue case4SourceBlock6KeysPart6Item3 rfl))))

theorem case4SourceBlock6RowsPart7Item0 : case4RowOk ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart7Item0 : decide (((6,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey) case4BEntry32 case4BEntryMem32 (by decide))

theorem case4SourceBlock6RowsPart7Item1 : case4RowOk ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry33 case4BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart7Item1 : decide (((6,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey) case4BEntry33 case4BEntryMem33 (by decide))

theorem case4SourceBlock6RowsPart7Item2 : case4RowOk ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart7Item2 : decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock6RowsPart7Item3 : case4RowOk ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart7Item3 : decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry37 case4BEntryMem37 (by decide))

theorem case4SourceBlock6RowsPart7 : case4RowsForBlock6Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part7, List.all_cons, List.all_nil, case4SourceBlock6RowsPart7Item0, case4SourceBlock6RowsPart7Item1, case4SourceBlock6RowsPart7Item2, case4SourceBlock6RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart7 :
    case4RowsForBlock6Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,4⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart7Item0 (case4BoolAndTrue case4SourceBlock6KeysPart7Item1 (case4BoolAndTrue case4SourceBlock6KeysPart7Item2 (case4BoolAndTrue case4SourceBlock6KeysPart7Item3 rfl))))

private theorem case4SourceBlock6RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry38.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry39.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry40.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry42.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry43.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry44.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry46.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry49.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart8Item0 : case4RowOk ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart8Item0 : decide (((6,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry38 case4BEntryMem38 (by decide))

theorem case4SourceBlock6RowsPart8Item1 : case4RowOk ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart8Item1 : decide (((6,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry39 case4BEntryMem39 (by decide))

theorem case4SourceBlock6RowsPart8Item2 : case4RowOk ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry40 case4BEntryMem40
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart8Item2 : decide (((6,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey) case4BEntry40 case4BEntryMem40 (by decide))

theorem case4SourceBlock6RowsPart8Item3 : case4RowOk ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart8Item3 : decide (((6,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry42 case4BEntryMem42 (by decide))

theorem case4SourceBlock6RowsPart8 : case4RowsForBlock6Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part8, List.all_cons, List.all_nil, case4SourceBlock6RowsPart8Item0, case4SourceBlock6RowsPart8Item1, case4SourceBlock6RowsPart8Item2, case4SourceBlock6RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart8 :
    case4RowsForBlock6Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart8Item0 (case4BoolAndTrue case4SourceBlock6KeysPart8Item1 (case4BoolAndTrue case4SourceBlock6KeysPart8Item2 (case4BoolAndTrue case4SourceBlock6KeysPart8Item3 rfl))))

theorem case4SourceBlock6RowsPart9Item0 : case4RowOk ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart9Item0 : decide (((6,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry43 case4BEntryMem43 (by decide))

theorem case4SourceBlock6RowsPart9Item1 : case4RowOk ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry44 case4BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart9Item1 : decide (((6,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey) case4BEntry44 case4BEntryMem44 (by decide))

theorem case4SourceBlock6RowsPart9Item2 : case4RowOk ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry46 case4BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart9Item2 : decide (((6,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey) case4BEntry46 case4BEntryMem46 (by decide))

theorem case4SourceBlock6RowsPart9Item3 : case4RowOk ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart9Item3 : decide (((6,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock6RowsPart9 : case4RowsForBlock6Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part9, List.all_cons, List.all_nil, case4SourceBlock6RowsPart9Item0, case4SourceBlock6RowsPart9Item1, case4SourceBlock6RowsPart9Item2, case4SourceBlock6RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart9 :
    case4RowsForBlock6Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart9Item0 (case4BoolAndTrue case4SourceBlock6KeysPart9Item1 (case4BoolAndTrue case4SourceBlock6KeysPart9Item2 (case4BoolAndTrue case4SourceBlock6KeysPart9Item3 rfl))))

private theorem case4SourceBlock6RowsPart10Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry50.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry51.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry52.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry55.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry56.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry64.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart10Item0 : case4RowOk ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart10Item0 : decide (((6,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock6RowsPart10Item1 : case4RowOk ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart10Item1 : decide (((6,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry51 case4BEntryMem51 (by decide))

theorem case4SourceBlock6RowsPart10Item2 : case4RowOk ((6,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart10Item2 : decide (((6,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry52 case4BEntryMem52 (by decide))

theorem case4SourceBlock6RowsPart10Item3 : case4RowOk ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart10Item3 : decide (((6,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry55 case4BEntryMem55 (by decide))

theorem case4SourceBlock6RowsPart10 : case4RowsForBlock6Part10.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part10, List.all_cons, List.all_nil, case4SourceBlock6RowsPart10Item0, case4SourceBlock6RowsPart10Item1, case4SourceBlock6RowsPart10Item2, case4SourceBlock6RowsPart10Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart10 :
    case4RowsForBlock6Part10.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,0,2,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart10Item0 (case4BoolAndTrue case4SourceBlock6KeysPart10Item1 (case4BoolAndTrue case4SourceBlock6KeysPart10Item2 (case4BoolAndTrue case4SourceBlock6KeysPart10Item3 rfl))))

theorem case4SourceBlock6RowsPart11Item0 : case4RowOk ((6,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart11Item0 : decide (((6,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry56 case4BEntryMem56 (by decide))

theorem case4SourceBlock6RowsPart11Item1 : case4RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart11Item1 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock6RowsPart11Item2 : case4RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart11Item2 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock6RowsPart11Item3 : case4RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart10Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart11Item3 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock6RowsPart11 : case4RowsForBlock6Part11.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part11, List.all_cons, List.all_nil, case4SourceBlock6RowsPart11Item0, case4SourceBlock6RowsPart11Item1, case4SourceBlock6RowsPart11Item2, case4SourceBlock6RowsPart11Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart11 :
    case4RowsForBlock6Part11.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,2,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart11Item0 (case4BoolAndTrue case4SourceBlock6KeysPart11Item1 (case4BoolAndTrue case4SourceBlock6KeysPart11Item2 (case4BoolAndTrue case4SourceBlock6KeysPart11Item3 rfl))))

private theorem case4SourceBlock6RowsPart12Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry69.2))) && (((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry74.2)))) = true := by decide +kernel

theorem case4SourceBlock6RowsPart12Item0 : case4RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).1).1).1)
theorem case4SourceBlock6KeysPart12Item0 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock6RowsPart12Item1 : case4RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).1).1).2)
theorem case4SourceBlock6KeysPart12Item1 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock6RowsPart12Item2 : case4RowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).1).2).1)
theorem case4SourceBlock6KeysPart12Item2 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock6RowsPart12Item3 : case4RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).1).2).2)
theorem case4SourceBlock6KeysPart12Item3 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock6RowsPart12 : case4RowsForBlock6Part12.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part12, List.all_cons, List.all_nil, case4SourceBlock6RowsPart12Item0, case4SourceBlock6RowsPart12Item1, case4SourceBlock6RowsPart12Item2, case4SourceBlock6RowsPart12Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart12 :
    case4RowsForBlock6Part12.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart12Item0 (case4BoolAndTrue case4SourceBlock6KeysPart12Item1 (case4BoolAndTrue case4SourceBlock6KeysPart12Item2 (case4BoolAndTrue case4SourceBlock6KeysPart12Item3 rfl))))

theorem case4SourceBlock6RowsPart13Item0 : case4RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).2).1).1)
theorem case4SourceBlock6KeysPart13Item0 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock6RowsPart13Item1 : case4RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).2).1).2)
theorem case4SourceBlock6KeysPart13Item1 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock6RowsPart13Item2 : case4RowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).2).2).1)
theorem case4SourceBlock6KeysPart13Item2 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock6RowsPart13Item3 : case4RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock6RowsPart12Item0_batch).2).2).2)
theorem case4SourceBlock6KeysPart13Item3 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock6RowsPart13 : case4RowsForBlock6Part13.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part13, List.all_cons, List.all_nil, case4SourceBlock6RowsPart13Item0, case4SourceBlock6RowsPart13Item1, case4SourceBlock6RowsPart13Item2, case4SourceBlock6RowsPart13Item3, Bool.true_and]

theorem case4SourceBlock6KeysPart13 :
    case4RowsForBlock6Part13.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart13Item0 (case4BoolAndTrue case4SourceBlock6KeysPart13Item1 (case4BoolAndTrue case4SourceBlock6KeysPart13Item2 (case4BoolAndTrue case4SourceBlock6KeysPart13Item3 rfl))))

private theorem case4SourceBlock6RowsPart14Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 6) case4BEntry75.2) = true := by decide +kernel

theorem case4SourceBlock6RowsPart14Item0 : case4RowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero case4SourceBlock6RowsPart14Item0_batch)
theorem case4SourceBlock6KeysPart14Item0 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock6RowsPart14 : case4RowsForBlock6Part14.all case4RowOk = true := by
  simp only [case4RowsForBlock6Part14, List.all_cons, List.all_nil, case4SourceBlock6RowsPart14Item0, Bool.true_and]

theorem case4SourceBlock6KeysPart14 :
    case4RowsForBlock6Part14.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock6KeysPart14Item0 rfl)

theorem case4SourceBlock6Rows :
    case4RangeCheck case4ActualBlockRowsOK 6 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock6.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock6RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock6RowsPart0 p hp

theorem case4SourceBlock6Keys :
    case4RangeCheck case4ActualBlockKeysOK 6 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock6KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock6KeysPart0 p hp


theorem case4SourceBlock7Enum :
    case4RangeCheck case4RowBlockCheck 7 1 = true :=
  case4BoundedRows_check 7 (by decide +kernel)

private theorem case4SourceBlock7RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry6.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry7.2)))) = true := by decide +kernel

theorem case4SourceBlock7RowsPart0Item0 : case4RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock7KeysPart0Item0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock7RowsPart0Item1 : case4RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock7KeysPart0Item1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock7RowsPart0Item2 : case4RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock7KeysPart0Item2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock7RowsPart0Item3 : case4RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock7KeysPart0Item3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock7RowsPart0 : case4RowsForBlock7Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part0, List.all_cons, List.all_nil, case4SourceBlock7RowsPart0Item0, case4SourceBlock7RowsPart0Item1, case4SourceBlock7RowsPart0Item2, case4SourceBlock7RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart0 :
    case4RowsForBlock7Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart0Item0 (case4BoolAndTrue case4SourceBlock7KeysPart0Item1 (case4BoolAndTrue case4SourceBlock7KeysPart0Item2 (case4BoolAndTrue case4SourceBlock7KeysPart0Item3 rfl))))

theorem case4SourceBlock7RowsPart1Item0 : case4RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock7KeysPart1Item0 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock7RowsPart1Item1 : case4RowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock7KeysPart1Item1 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock7RowsPart1Item2 : case4RowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock7KeysPart1Item2 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry6 case4BEntryMem6 (by decide))

theorem case4SourceBlock7RowsPart1Item3 : case4RowOk ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock7KeysPart1Item3 : decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry7 case4BEntryMem7 (by decide))

theorem case4SourceBlock7RowsPart1 : case4RowsForBlock7Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part1, List.all_cons, List.all_nil, case4SourceBlock7RowsPart1Item0, case4SourceBlock7RowsPart1Item1, case4SourceBlock7RowsPart1Item2, case4SourceBlock7RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart1 :
    case4RowsForBlock7Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart1Item0 (case4BoolAndTrue case4SourceBlock7KeysPart1Item1 (case4BoolAndTrue case4SourceBlock7KeysPart1Item2 (case4BoolAndTrue case4SourceBlock7KeysPart1Item3 rfl))))

private theorem case4SourceBlock7RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry12.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry13.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry14.2))) && (((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry15.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry16.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry21.2)))) = true := by decide +kernel

theorem case4SourceBlock7RowsPart2Item0 : case4RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock7KeysPart2Item0 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock7RowsPart2Item1 : case4RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock7KeysPart2Item1 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock7RowsPart2Item2 : case4RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock7KeysPart2Item2 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock7RowsPart2Item3 : case4RowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock7KeysPart2Item3 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock7RowsPart2 : case4RowsForBlock7Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part2, List.all_cons, List.all_nil, case4SourceBlock7RowsPart2Item0, case4SourceBlock7RowsPart2Item1, case4SourceBlock7RowsPart2Item2, case4SourceBlock7RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart2 :
    case4RowsForBlock7Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart2Item0 (case4BoolAndTrue case4SourceBlock7KeysPart2Item1 (case4BoolAndTrue case4SourceBlock7KeysPart2Item2 (case4BoolAndTrue case4SourceBlock7KeysPart2Item3 rfl))))

theorem case4SourceBlock7RowsPart3Item0 : case4RowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock7KeysPart3Item0 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry15 case4BEntryMem15 (by decide))

theorem case4SourceBlock7RowsPart3Item1 : case4RowOk ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock7KeysPart3Item1 : decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry16 case4BEntryMem16 (by decide))

theorem case4SourceBlock7RowsPart3Item2 : case4RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock7KeysPart3Item2 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock7RowsPart3Item3 : case4RowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock7KeysPart3Item3 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock7RowsPart3 : case4RowsForBlock7Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part3, List.all_cons, List.all_nil, case4SourceBlock7RowsPart3Item0, case4SourceBlock7RowsPart3Item1, case4SourceBlock7RowsPart3Item2, case4SourceBlock7RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart3 :
    case4RowsForBlock7Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart3Item0 (case4BoolAndTrue case4SourceBlock7KeysPart3Item1 (case4BoolAndTrue case4SourceBlock7KeysPart3Item2 (case4BoolAndTrue case4SourceBlock7KeysPart3Item3 rfl))))

private theorem case4SourceBlock7RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry22.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry23.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry27.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry28.2))) && (((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry36.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry49.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry50.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry62.2)))) = true := by decide +kernel

theorem case4SourceBlock7RowsPart4Item0 : case4RowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock7KeysPart4Item0 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry22 case4BEntryMem22 (by decide))

theorem case4SourceBlock7RowsPart4Item1 : case4RowOk ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock7KeysPart4Item1 : decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry23 case4BEntryMem23 (by decide))

theorem case4SourceBlock7RowsPart4Item2 : case4RowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock7KeysPart4Item2 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry27 case4BEntryMem27 (by decide))

theorem case4SourceBlock7RowsPart4Item3 : case4RowOk ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock7KeysPart4Item3 : decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry28 case4BEntryMem28 (by decide))

theorem case4SourceBlock7RowsPart4 : case4RowsForBlock7Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part4, List.all_cons, List.all_nil, case4SourceBlock7RowsPart4Item0, case4SourceBlock7RowsPart4Item1, case4SourceBlock7RowsPart4Item2, case4SourceBlock7RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart4 :
    case4RowsForBlock7Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart4Item0 (case4BoolAndTrue case4SourceBlock7KeysPart4Item1 (case4BoolAndTrue case4SourceBlock7KeysPart4Item2 (case4BoolAndTrue case4SourceBlock7KeysPart4Item3 rfl))))

theorem case4SourceBlock7RowsPart5Item0 : case4RowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock7KeysPart5Item0 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock7RowsPart5Item1 : case4RowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock7KeysPart5Item1 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry49 case4BEntryMem49 (by decide))

theorem case4SourceBlock7RowsPart5Item2 : case4RowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock7KeysPart5Item2 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry50 case4BEntryMem50 (by decide))

theorem case4SourceBlock7RowsPart5Item3 : case4RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock7KeysPart5Item3 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock7RowsPart5 : case4RowsForBlock7Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part5, List.all_cons, List.all_nil, case4SourceBlock7RowsPart5Item0, case4SourceBlock7RowsPart5Item1, case4SourceBlock7RowsPart5Item2, case4SourceBlock7RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart5 :
    case4RowsForBlock7Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart5Item0 (case4BoolAndTrue case4SourceBlock7KeysPart5Item1 (case4BoolAndTrue case4SourceBlock7KeysPart5Item2 (case4BoolAndTrue case4SourceBlock7KeysPart5Item3 rfl))))

private theorem case4SourceBlock7RowsPart6Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry64.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry66.2))) && (((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry68.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock7RowsPart6Item0 : case4RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).1).1).1)
theorem case4SourceBlock7KeysPart6Item0 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock7RowsPart6Item1 : case4RowOk ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).1).1).2)
theorem case4SourceBlock7KeysPart6Item1 : decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock7RowsPart6Item2 : case4RowOk ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).1).2).1)
theorem case4SourceBlock7KeysPart6Item2 : decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock7RowsPart6Item3 : case4RowOk ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).1).2).2)
theorem case4SourceBlock7KeysPart6Item3 : decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock7RowsPart6 : case4RowsForBlock7Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part6, List.all_cons, List.all_nil, case4SourceBlock7RowsPart6Item0, case4SourceBlock7RowsPart6Item1, case4SourceBlock7RowsPart6Item2, case4SourceBlock7RowsPart6Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart6 :
    case4RowsForBlock7Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart6Item0 (case4BoolAndTrue case4SourceBlock7KeysPart6Item1 (case4BoolAndTrue case4SourceBlock7KeysPart6Item2 (case4BoolAndTrue case4SourceBlock7KeysPart6Item3 rfl))))

theorem case4SourceBlock7RowsPart7Item0 : case4RowOk ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).2).1).1)
theorem case4SourceBlock7KeysPart7Item0 : decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock7RowsPart7Item1 : case4RowOk ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).2).1).2)
theorem case4SourceBlock7KeysPart7Item1 : decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock7RowsPart7Item2 : case4RowOk ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).2).2).1)
theorem case4SourceBlock7KeysPart7Item2 : decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock7RowsPart7Item3 : case4RowOk ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart6Item0_batch).2).2).2)
theorem case4SourceBlock7KeysPart7Item3 : decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock7RowsPart7 : case4RowsForBlock7Part7.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part7, List.all_cons, List.all_nil, case4SourceBlock7RowsPart7Item0, case4SourceBlock7RowsPart7Item1, case4SourceBlock7RowsPart7Item2, case4SourceBlock7RowsPart7Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart7 :
    case4RowsForBlock7Part7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart7Item0 (case4BoolAndTrue case4SourceBlock7KeysPart7Item1 (case4BoolAndTrue case4SourceBlock7KeysPart7Item2 (case4BoolAndTrue case4SourceBlock7KeysPart7Item3 rfl))))

private theorem case4SourceBlock7RowsPart8Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry72.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry74.2))) && (((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry76.2)) && ((sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 7) case4BEntry78.2)))) = true := by decide +kernel

theorem case4SourceBlock7RowsPart8Item0 : case4RowOk ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).1).1).1)
theorem case4SourceBlock7KeysPart8Item0 : decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock7RowsPart8Item1 : case4RowOk ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).1).1).2)
theorem case4SourceBlock7KeysPart8Item1 : decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock7RowsPart8Item2 : case4RowOk ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).1).2).1)
theorem case4SourceBlock7KeysPart8Item2 : decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock7RowsPart8Item3 : case4RowOk ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).1).2).2)
theorem case4SourceBlock7KeysPart8Item3 : decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock7RowsPart8 : case4RowsForBlock7Part8.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part8, List.all_cons, List.all_nil, case4SourceBlock7RowsPart8Item0, case4SourceBlock7RowsPart8Item1, case4SourceBlock7RowsPart8Item2, case4SourceBlock7RowsPart8Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart8 :
    case4RowsForBlock7Part8.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart8Item0 (case4BoolAndTrue case4SourceBlock7KeysPart8Item1 (case4BoolAndTrue case4SourceBlock7KeysPart8Item2 (case4BoolAndTrue case4SourceBlock7KeysPart8Item3 rfl))))

theorem case4SourceBlock7RowsPart9Item0 : case4RowOk ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).2).1).1)
theorem case4SourceBlock7KeysPart9Item0 : decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock7RowsPart9Item1 : case4RowOk ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).2).1).2)
theorem case4SourceBlock7KeysPart9Item1 : decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock7RowsPart9Item2 : case4RowOk ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).2).2).1)
theorem case4SourceBlock7KeysPart9Item2 : decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock7RowsPart9Item3 : case4RowOk ((7,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((7,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock7RowsPart8Item0_batch).2).2).2)
theorem case4SourceBlock7KeysPart9Item3 : decide (((7,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((7,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry78 case4BEntryMem78 (by decide))

theorem case4SourceBlock7RowsPart9 : case4RowsForBlock7Part9.all case4RowOk = true := by
  simp only [case4RowsForBlock7Part9, List.all_cons, List.all_nil, case4SourceBlock7RowsPart9Item0, case4SourceBlock7RowsPart9Item1, case4SourceBlock7RowsPart9Item2, case4SourceBlock7RowsPart9Item3, Bool.true_and]

theorem case4SourceBlock7KeysPart9 :
    case4RowsForBlock7Part9.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((7,⟨1,1,2,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock7KeysPart9Item0 (case4BoolAndTrue case4SourceBlock7KeysPart9Item1 (case4BoolAndTrue case4SourceBlock7KeysPart9Item2 (case4BoolAndTrue case4SourceBlock7KeysPart9Item3 rfl))))

theorem case4SourceBlock7Rows :
    case4RangeCheck case4ActualBlockRowsOK 7 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock7.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock7RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock7RowsPart0 p hp

theorem case4SourceBlock7Keys :
    case4RangeCheck case4ActualBlockKeysOK 7 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock7.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock7KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock7KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
