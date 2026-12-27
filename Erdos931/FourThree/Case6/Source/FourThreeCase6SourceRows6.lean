module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowBoolCore
public import Erdos931.FourThree.Case6.Core.FourThreeCase6AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock6Enum :
    case6RangeCheck case6RowBlockCheck 6 1 = true :=
  case6BoundedRows_check 6 (by decide +kernel)

private theorem case6SourceBlock6RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry10.2)))) = true := by decide +kernel

theorem case6SourceBlock6RowsPart0Item0 : case6RowOk ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock6KeysPart0Item0 : decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock6RowsPart0Item1 : case6RowOk ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock6KeysPart0Item1 : decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock6RowsPart0Item2 : case6RowOk ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock6KeysPart0Item2 : decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock6RowsPart0Item3 : case6RowOk ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock6KeysPart0Item3 : decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock6RowsPart0 : case6RowsForBlock6Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part0, List.all_cons, List.all_nil, case6SourceBlock6RowsPart0Item0, case6SourceBlock6RowsPart0Item1, case6SourceBlock6RowsPart0Item2, case6SourceBlock6RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart0 :
    case6RowsForBlock6Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart0Item0 (case6BoolAndTrue case6SourceBlock6KeysPart0Item1 (case6BoolAndTrue case6SourceBlock6KeysPart0Item2 (case6BoolAndTrue case6SourceBlock6KeysPart0Item3 rfl))))

theorem case6SourceBlock6RowsPart1Item0 : case6RowOk ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock6KeysPart1Item0 : decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock6RowsPart1Item1 : case6RowOk ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock6KeysPart1Item1 : decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock6RowsPart1Item2 : case6RowOk ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock6KeysPart1Item2 : decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock6RowsPart1Item3 : case6RowOk ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock6KeysPart1Item3 : decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock6RowsPart1 : case6RowsForBlock6Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part1, List.all_cons, List.all_nil, case6SourceBlock6RowsPart1Item0, case6SourceBlock6RowsPart1Item1, case6SourceBlock6RowsPart1Item2, case6SourceBlock6RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart1 :
    case6RowsForBlock6Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart1Item0 (case6BoolAndTrue case6SourceBlock6KeysPart1Item1 (case6BoolAndTrue case6SourceBlock6KeysPart1Item2 (case6BoolAndTrue case6SourceBlock6KeysPart1Item3 rfl))))

private theorem case6SourceBlock6RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry12.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry13.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry14.2))) && (((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry19.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry24.2)))) = true := by decide +kernel

theorem case6SourceBlock6RowsPart2Item0 : case6RowOk ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock6KeysPart2Item0 : decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock6RowsPart2Item1 : case6RowOk ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock6KeysPart2Item1 : decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock6RowsPart2Item2 : case6RowOk ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock6KeysPart2Item2 : decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock6RowsPart2Item3 : case6RowOk ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock6KeysPart2Item3 : decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock6RowsPart2 : case6RowsForBlock6Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part2, List.all_cons, List.all_nil, case6SourceBlock6RowsPart2Item0, case6SourceBlock6RowsPart2Item1, case6SourceBlock6RowsPart2Item2, case6SourceBlock6RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart2 :
    case6RowsForBlock6Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart2Item0 (case6BoolAndTrue case6SourceBlock6KeysPart2Item1 (case6BoolAndTrue case6SourceBlock6KeysPart2Item2 (case6BoolAndTrue case6SourceBlock6KeysPart2Item3 rfl))))

theorem case6SourceBlock6RowsPart3Item0 : case6RowOk ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock6KeysPart3Item0 : decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock6RowsPart3Item1 : case6RowOk ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock6KeysPart3Item1 : decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock6RowsPart3Item2 : case6RowOk ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock6KeysPart3Item2 : decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock6RowsPart3Item3 : case6RowOk ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock6KeysPart3Item3 : decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock6RowsPart3 : case6RowsForBlock6Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part3, List.all_cons, List.all_nil, case6SourceBlock6RowsPart3Item0, case6SourceBlock6RowsPart3Item1, case6SourceBlock6RowsPart3Item2, case6SourceBlock6RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart3 :
    case6RowsForBlock6Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart3Item0 (case6BoolAndTrue case6SourceBlock6KeysPart3Item1 (case6BoolAndTrue case6SourceBlock6KeysPart3Item2 (case6BoolAndTrue case6SourceBlock6KeysPart3Item3 rfl))))

private theorem case6SourceBlock6RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry31.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry60.2))) && (((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry62.2)) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry64.2)))) = true := by decide +kernel

theorem case6SourceBlock6RowsPart4Item0 : case6RowOk ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock6KeysPart4Item0 : decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock6RowsPart4Item1 : case6RowOk ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock6KeysPart4Item1 : decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock6RowsPart4Item2 : case6RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock6KeysPart4Item2 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock6RowsPart4Item3 : case6RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock6KeysPart4Item3 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock6RowsPart4 : case6RowsForBlock6Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part4, List.all_cons, List.all_nil, case6SourceBlock6RowsPart4Item0, case6SourceBlock6RowsPart4Item1, case6SourceBlock6RowsPart4Item2, case6SourceBlock6RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart4 :
    case6RowsForBlock6Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart4Item0 (case6BoolAndTrue case6SourceBlock6KeysPart4Item1 (case6BoolAndTrue case6SourceBlock6KeysPart4Item2 (case6BoolAndTrue case6SourceBlock6KeysPart4Item3 rfl))))

theorem case6SourceBlock6RowsPart5Item0 : case6RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock6KeysPart5Item0 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock6RowsPart5Item1 : case6RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock6KeysPart5Item1 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock6RowsPart5Item2 : case6RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock6KeysPart5Item2 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock6RowsPart5Item3 : case6RowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock6KeysPart5Item3 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock6RowsPart5 : case6RowsForBlock6Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part5, List.all_cons, List.all_nil, case6SourceBlock6RowsPart5Item0, case6SourceBlock6RowsPart5Item1, case6SourceBlock6RowsPart5Item2, case6SourceBlock6RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart5 :
    case6RowsForBlock6Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart5Item0 (case6BoolAndTrue case6SourceBlock6KeysPart5Item1 (case6BoolAndTrue case6SourceBlock6KeysPart5Item2 (case6BoolAndTrue case6SourceBlock6KeysPart5Item3 rfl))))

private theorem case6SourceBlock6RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry65.2) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry66.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry67.2))) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry68.2) && ((sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 6) case6BEntry70.2)))) = true := by decide +kernel

theorem case6SourceBlock6RowsPart6Item0 : case6RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).1).1)
theorem case6SourceBlock6KeysPart6Item0 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock6RowsPart6Item1 : case6RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock6KeysPart6Item1 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock6RowsPart6Item2 : case6RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock6KeysPart6Item2 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock6RowsPart6Item3 : case6RowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).2).1)
theorem case6SourceBlock6KeysPart6Item3 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock6RowsPart6 : case6RowsForBlock6Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part6, List.all_cons, List.all_nil, case6SourceBlock6RowsPart6Item0, case6SourceBlock6RowsPart6Item1, case6SourceBlock6RowsPart6Item2, case6SourceBlock6RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock6KeysPart6 :
    case6RowsForBlock6Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart6Item0 (case6BoolAndTrue case6SourceBlock6KeysPart6Item1 (case6BoolAndTrue case6SourceBlock6KeysPart6Item2 (case6BoolAndTrue case6SourceBlock6KeysPart6Item3 rfl))))

theorem case6SourceBlock6RowsPart7Item0 : case6RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock6KeysPart7Item0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock6RowsPart7Item1 : case6RowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock6RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock6KeysPart7Item1 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock6RowsPart7 : case6RowsForBlock6Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock6Part7, List.all_cons, List.all_nil, case6SourceBlock6RowsPart7Item0, case6SourceBlock6RowsPart7Item1, Bool.true_and]

theorem case6SourceBlock6KeysPart7 :
    case6RowsForBlock6Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock6KeysPart7Item0 (case6BoolAndTrue case6SourceBlock6KeysPart7Item1 rfl))

theorem case6SourceBlock6Rows :
    case6RangeCheck case6ActualBlockRowsOK 6 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock6.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock6RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock6RowsPart0 p hp

theorem case6SourceBlock6Keys :
    case6RangeCheck case6ActualBlockKeysOK 6 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock6KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock6KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock7Enum :
    case6RangeCheck case6RowBlockCheck 7 1 = true :=
  case6BoundedRows_check 7 (by decide +kernel)

private theorem case6SourceBlock7RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry10.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry11.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry12.2)))) = true := by decide +kernel

theorem case6SourceBlock7RowsPart0Item0 : case6RowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock7KeysPart0Item0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock7RowsPart0Item1 : case6RowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock7KeysPart0Item1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock7RowsPart0Item2 : case6RowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock7KeysPart0Item2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock7RowsPart0Item3 : case6RowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock7KeysPart0Item3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock7RowsPart0 : case6RowsForBlock7Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part0, List.all_cons, List.all_nil, case6SourceBlock7RowsPart0Item0, case6SourceBlock7RowsPart0Item1, case6SourceBlock7RowsPart0Item2, case6SourceBlock7RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart0 :
    case6RowsForBlock7Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart0Item0 (case6BoolAndTrue case6SourceBlock7KeysPart0Item1 (case6BoolAndTrue case6SourceBlock7KeysPart0Item2 (case6BoolAndTrue case6SourceBlock7KeysPart0Item3 rfl))))

theorem case6SourceBlock7RowsPart1Item0 : case6RowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock7KeysPart1Item0 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock7RowsPart1Item1 : case6RowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock7KeysPart1Item1 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock7RowsPart1Item2 : case6RowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock7KeysPart1Item2 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock7RowsPart1Item3 : case6RowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock7KeysPart1Item3 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock7RowsPart1 : case6RowsForBlock7Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part1, List.all_cons, List.all_nil, case6SourceBlock7RowsPart1Item0, case6SourceBlock7RowsPart1Item1, case6SourceBlock7RowsPart1Item2, case6SourceBlock7RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart1 :
    case6RowsForBlock7Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart1Item0 (case6BoolAndTrue case6SourceBlock7KeysPart1Item1 (case6BoolAndTrue case6SourceBlock7KeysPart1Item2 (case6BoolAndTrue case6SourceBlock7KeysPart1Item3 rfl))))

private theorem case6SourceBlock7RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry59.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry61.2))) && (((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry63.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry64.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry71.2)))) = true := by decide +kernel

theorem case6SourceBlock7RowsPart2Item0 : case6RowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock7KeysPart2Item0 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock7RowsPart2Item1 : case6RowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock7KeysPart2Item1 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock7RowsPart2Item2 : case6RowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock7KeysPart2Item2 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock7RowsPart2Item3 : case6RowOk ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock7KeysPart2Item3 : decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock7RowsPart2 : case6RowsForBlock7Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part2, List.all_cons, List.all_nil, case6SourceBlock7RowsPart2Item0, case6SourceBlock7RowsPart2Item1, case6SourceBlock7RowsPart2Item2, case6SourceBlock7RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart2 :
    case6RowsForBlock7Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart2Item0 (case6BoolAndTrue case6SourceBlock7KeysPart2Item1 (case6BoolAndTrue case6SourceBlock7KeysPart2Item2 (case6BoolAndTrue case6SourceBlock7KeysPart2Item3 rfl))))

theorem case6SourceBlock7RowsPart3Item0 : case6RowOk ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock7KeysPart3Item0 : decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock7RowsPart3Item1 : case6RowOk ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock7KeysPart3Item1 : decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock7RowsPart3Item2 : case6RowOk ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock7KeysPart3Item2 : decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock7RowsPart3Item3 : case6RowOk ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock7KeysPart3Item3 : decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock7RowsPart3 : case6RowsForBlock7Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part3, List.all_cons, List.all_nil, case6SourceBlock7RowsPart3Item0, case6SourceBlock7RowsPart3Item1, case6SourceBlock7RowsPart3Item2, case6SourceBlock7RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart3 :
    case6RowsForBlock7Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart3Item0 (case6BoolAndTrue case6SourceBlock7KeysPart3Item1 (case6BoolAndTrue case6SourceBlock7KeysPart3Item2 (case6BoolAndTrue case6SourceBlock7KeysPart3Item3 rfl))))

private theorem case6SourceBlock7RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry68.2))) && (((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry69.2)) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry70.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry73.2)))) = true := by decide +kernel

theorem case6SourceBlock7RowsPart4Item0 : case6RowOk ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock7KeysPart4Item0 : decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock7RowsPart4Item1 : case6RowOk ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock7KeysPart4Item1 : decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock7RowsPart4Item2 : case6RowOk ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock7KeysPart4Item2 : decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock7RowsPart4Item3 : case6RowOk ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock7KeysPart4Item3 : decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock7RowsPart4 : case6RowsForBlock7Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part4, List.all_cons, List.all_nil, case6SourceBlock7RowsPart4Item0, case6SourceBlock7RowsPart4Item1, case6SourceBlock7RowsPart4Item2, case6SourceBlock7RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart4 :
    case6RowsForBlock7Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart4Item0 (case6BoolAndTrue case6SourceBlock7KeysPart4Item1 (case6BoolAndTrue case6SourceBlock7KeysPart4Item2 (case6BoolAndTrue case6SourceBlock7KeysPart4Item3 rfl))))

theorem case6SourceBlock7RowsPart5Item0 : case6RowOk ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock7KeysPart5Item0 : decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock7RowsPart5Item1 : case6RowOk ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock7KeysPart5Item1 : decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock7RowsPart5Item2 : case6RowOk ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock7KeysPart5Item2 : decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock7RowsPart5Item3 : case6RowOk ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock7KeysPart5Item3 : decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock7RowsPart5 : case6RowsForBlock7Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part5, List.all_cons, List.all_nil, case6SourceBlock7RowsPart5Item0, case6SourceBlock7RowsPart5Item1, case6SourceBlock7RowsPart5Item2, case6SourceBlock7RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock7KeysPart5 :
    case6RowsForBlock7Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart5Item0 (case6BoolAndTrue case6SourceBlock7KeysPart5Item1 (case6BoolAndTrue case6SourceBlock7KeysPart5Item2 (case6BoolAndTrue case6SourceBlock7KeysPart5Item3 rfl))))

private theorem case6SourceBlock7RowsPart6Item0_batch :
    ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry74.2) && ((sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 7) case6BEntry81.2))) = true := by decide +kernel

theorem case6SourceBlock7RowsPart6Item0 : case6RowOk ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split case6SourceBlock7RowsPart6Item0_batch).1)
theorem case6SourceBlock7KeysPart6Item0 : decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock7RowsPart6Item1 : case6RowOk ((7,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart6Item0_batch).2).1)
theorem case6SourceBlock7KeysPart6Item1 : decide (((7,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock7RowsPart6Item2 : case6RowOk ((7,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((7,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock7RowsPart6Item0_batch).2).2)
theorem case6SourceBlock7KeysPart6Item2 : decide (((7,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((7,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock7RowsPart6 : case6RowsForBlock7Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock7Part6, List.all_cons, List.all_nil, case6SourceBlock7RowsPart6Item0, case6SourceBlock7RowsPart6Item1, case6SourceBlock7RowsPart6Item2, Bool.true_and]

theorem case6SourceBlock7KeysPart6 :
    case6RowsForBlock7Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((7,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((7,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock7KeysPart6Item0 (case6BoolAndTrue case6SourceBlock7KeysPart6Item1 (case6BoolAndTrue case6SourceBlock7KeysPart6Item2 rfl)))

theorem case6SourceBlock7Rows :
    case6RangeCheck case6ActualBlockRowsOK 7 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock7.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock7RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock7RowsPart0 p hp

theorem case6SourceBlock7Keys :
    case6RangeCheck case6ActualBlockKeysOK 7 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock7 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock7KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock7KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock8Enum :
    case6RangeCheck case6RowBlockCheck 8 1 = true :=
  case6BoundedRows_check 8 (by decide +kernel)

private theorem case6SourceBlock8RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry10.2))) && (((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry59.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry60.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry61.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry62.2)))) = true := by decide +kernel

theorem case6SourceBlock8RowsPart0Item0 : case6RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock8KeysPart0Item0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock8RowsPart0Item1 : case6RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock8KeysPart0Item1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock8RowsPart0Item2 : case6RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock8KeysPart0Item2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock8RowsPart0Item3 : case6RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock8KeysPart0Item3 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock8RowsPart0 : case6RowsForBlock8Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part0, List.all_cons, List.all_nil, case6SourceBlock8RowsPart0Item0, case6SourceBlock8RowsPart0Item1, case6SourceBlock8RowsPart0Item2, case6SourceBlock8RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart0 :
    case6RowsForBlock8Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart0Item0 (case6BoolAndTrue case6SourceBlock8KeysPart0Item1 (case6BoolAndTrue case6SourceBlock8KeysPart0Item2 (case6BoolAndTrue case6SourceBlock8KeysPart0Item3 rfl))))

theorem case6SourceBlock8RowsPart1Item0 : case6RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock8KeysPart1Item0 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock8RowsPart1Item1 : case6RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock8KeysPart1Item1 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock8RowsPart1Item2 : case6RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock8KeysPart1Item2 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock8RowsPart1Item3 : case6RowOk ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock8KeysPart1Item3 : decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock8RowsPart1 : case6RowsForBlock8Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part1, List.all_cons, List.all_nil, case6SourceBlock8RowsPart1Item0, case6SourceBlock8RowsPart1Item1, case6SourceBlock8RowsPart1Item2, case6SourceBlock8RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart1 :
    case6RowsForBlock8Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart1Item0 (case6BoolAndTrue case6SourceBlock8KeysPart1Item1 (case6BoolAndTrue case6SourceBlock8KeysPart1Item2 (case6BoolAndTrue case6SourceBlock8KeysPart1Item3 rfl))))

private theorem case6SourceBlock8RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry64.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry71.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry77.2))) && (((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry66.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry68.2)))) = true := by decide +kernel

theorem case6SourceBlock8RowsPart2Item0 : case6RowOk ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock8KeysPart2Item0 : decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock8RowsPart2Item1 : case6RowOk ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock8KeysPart2Item1 : decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock8RowsPart2Item2 : case6RowOk ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock8KeysPart2Item2 : decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock8RowsPart2Item3 : case6RowOk ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock8KeysPart2Item3 : decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock8RowsPart2 : case6RowsForBlock8Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part2, List.all_cons, List.all_nil, case6SourceBlock8RowsPart2Item0, case6SourceBlock8RowsPart2Item1, case6SourceBlock8RowsPart2Item2, case6SourceBlock8RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart2 :
    case6RowsForBlock8Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart2Item0 (case6BoolAndTrue case6SourceBlock8KeysPart2Item1 (case6BoolAndTrue case6SourceBlock8KeysPart2Item2 (case6BoolAndTrue case6SourceBlock8KeysPart2Item3 rfl))))

theorem case6SourceBlock8RowsPart3Item0 : case6RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock8KeysPart3Item0 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock8RowsPart3Item1 : case6RowOk ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock8KeysPart3Item1 : decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock8RowsPart3Item2 : case6RowOk ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock8KeysPart3Item2 : decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock8RowsPart3Item3 : case6RowOk ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock8KeysPart3Item3 : decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock8RowsPart3 : case6RowsForBlock8Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part3, List.all_cons, List.all_nil, case6SourceBlock8RowsPart3Item0, case6SourceBlock8RowsPart3Item1, case6SourceBlock8RowsPart3Item2, case6SourceBlock8RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart3 :
    case6RowsForBlock8Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart3Item0 (case6BoolAndTrue case6SourceBlock8KeysPart3Item1 (case6BoolAndTrue case6SourceBlock8KeysPart3Item2 (case6BoolAndTrue case6SourceBlock8KeysPart3Item3 rfl))))

private theorem case6SourceBlock8RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry78.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry69.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry70.2))) && (((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry73.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry79.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry80.2)))) = true := by decide +kernel

theorem case6SourceBlock8RowsPart4Item0 : case6RowOk ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock8KeysPart4Item0 : decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock8RowsPart4Item1 : case6RowOk ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock8KeysPart4Item1 : decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock8RowsPart4Item2 : case6RowOk ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock8KeysPart4Item2 : decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock8RowsPart4Item3 : case6RowOk ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock8KeysPart4Item3 : decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock8RowsPart4 : case6RowsForBlock8Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part4, List.all_cons, List.all_nil, case6SourceBlock8RowsPart4Item0, case6SourceBlock8RowsPart4Item1, case6SourceBlock8RowsPart4Item2, case6SourceBlock8RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart4 :
    case6RowsForBlock8Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart4Item0 (case6BoolAndTrue case6SourceBlock8KeysPart4Item1 (case6BoolAndTrue case6SourceBlock8KeysPart4Item2 (case6BoolAndTrue case6SourceBlock8KeysPart4Item3 rfl))))

theorem case6SourceBlock8RowsPart5Item0 : case6RowOk ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock8KeysPart5Item0 : decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock8RowsPart5Item1 : case6RowOk ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock8KeysPart5Item1 : decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock8RowsPart5Item2 : case6RowOk ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock8KeysPart5Item2 : decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock8RowsPart5Item3 : case6RowOk ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock8KeysPart5Item3 : decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock8RowsPart5 : case6RowsForBlock8Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part5, List.all_cons, List.all_nil, case6SourceBlock8RowsPart5Item0, case6SourceBlock8RowsPart5Item1, case6SourceBlock8RowsPart5Item2, case6SourceBlock8RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart5 :
    case6RowsForBlock8Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart5Item0 (case6BoolAndTrue case6SourceBlock8KeysPart5Item1 (case6BoolAndTrue case6SourceBlock8KeysPart5Item2 (case6BoolAndTrue case6SourceBlock8KeysPart5Item3 rfl))))

private theorem case6SourceBlock8RowsPart6Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry75.2) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry81.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry82.2))) && (((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry90.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry83.2)) && ((sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry92.2) && (sparseRow (case6LookupBlock case6BlockCache 8) case6BEntry76.2)))) = true := by decide +kernel

theorem case6SourceBlock8RowsPart6Item0 : case6RowOk ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).1).1)
theorem case6SourceBlock8KeysPart6Item0 : decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock8RowsPart6Item1 : case6RowOk ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock8KeysPart6Item1 : decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock8RowsPart6Item2 : case6RowOk ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock8KeysPart6Item2 : decide (((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock8RowsPart6Item3 : case6RowOk ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock8KeysPart6Item3 : decide (((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock8RowsPart6 : case6RowsForBlock8Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part6, List.all_cons, List.all_nil, case6SourceBlock8RowsPart6Item0, case6SourceBlock8RowsPart6Item1, case6SourceBlock8RowsPart6Item2, case6SourceBlock8RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock8KeysPart6 :
    case6RowsForBlock8Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart6Item0 (case6BoolAndTrue case6SourceBlock8KeysPart6Item1 (case6BoolAndTrue case6SourceBlock8KeysPart6Item2 (case6BoolAndTrue case6SourceBlock8KeysPart6Item3 rfl))))

theorem case6SourceBlock8RowsPart7Item0 : case6RowOk ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock8KeysPart7Item0 : decide (((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock8RowsPart7Item1 : case6RowOk ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock8KeysPart7Item1 : decide (((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock8RowsPart7Item2 : case6RowOk ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock8RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock8KeysPart7Item2 : decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock8RowsPart7 : case6RowsForBlock8Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock8Part7, List.all_cons, List.all_nil, case6SourceBlock8RowsPart7Item0, case6SourceBlock8RowsPart7Item1, case6SourceBlock8RowsPart7Item2, Bool.true_and]

theorem case6SourceBlock8KeysPart7 :
    case6RowsForBlock8Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((8,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((8,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true))) = true
  exact (case6BoolAndTrue case6SourceBlock8KeysPart7Item0 (case6BoolAndTrue case6SourceBlock8KeysPart7Item1 (case6BoolAndTrue case6SourceBlock8KeysPart7Item2 rfl)))

theorem case6SourceBlock8Rows :
    case6RangeCheck case6ActualBlockRowsOK 8 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock8.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock8RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock8RowsPart0 p hp

theorem case6SourceBlock8Keys :
    case6RangeCheck case6ActualBlockKeysOK 8 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock8 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock8KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock8KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock9Enum :
    case6RangeCheck case6RowBlockCheck 9 1 = true :=
  case6BoundedRows_check 9 (by decide +kernel)

private theorem case6SourceBlock9RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry59.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry61.2))) && (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry62.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry63.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry64.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry71.2)))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart0Item0 : case6RowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock9KeysPart0Item0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock9RowsPart0Item1 : case6RowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock9KeysPart0Item1 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock9RowsPart0Item2 : case6RowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock9KeysPart0Item2 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock9RowsPart0Item3 : case6RowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock9KeysPart0Item3 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock9RowsPart0 : case6RowsForBlock9Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part0, List.all_cons, List.all_nil, case6SourceBlock9RowsPart0Item0, case6SourceBlock9RowsPart0Item1, case6SourceBlock9RowsPart0Item2, case6SourceBlock9RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart0 :
    case6RowsForBlock9Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart0Item0 (case6BoolAndTrue case6SourceBlock9KeysPart0Item1 (case6BoolAndTrue case6SourceBlock9KeysPart0Item2 (case6BoolAndTrue case6SourceBlock9KeysPart0Item3 rfl))))

theorem case6SourceBlock9RowsPart1Item0 : case6RowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock9KeysPart1Item0 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock9RowsPart1Item1 : case6RowOk ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock9KeysPart1Item1 : decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock9RowsPart1Item2 : case6RowOk ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock9KeysPart1Item2 : decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry64 case6BEntryMem64 (by decide))

theorem case6SourceBlock9RowsPart1Item3 : case6RowOk ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock9KeysPart1Item3 : decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry71 case6BEntryMem71 (by decide))

theorem case6SourceBlock9RowsPart1 : case6RowsForBlock9Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part1, List.all_cons, List.all_nil, case6SourceBlock9RowsPart1Item0, case6SourceBlock9RowsPart1Item1, case6SourceBlock9RowsPart1Item2, case6SourceBlock9RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart1 :
    case6RowsForBlock9Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart1Item0 (case6BoolAndTrue case6SourceBlock9KeysPart1Item1 (case6BoolAndTrue case6SourceBlock9KeysPart1Item2 (case6BoolAndTrue case6SourceBlock9KeysPart1Item3 rfl))))

private theorem case6SourceBlock9RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry77.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry85.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry66.2))) && (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry68.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry72.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry78.2)))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart2Item0 : case6RowOk ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock9KeysPart2Item0 : decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry77 case6BEntryMem77 (by decide))

theorem case6SourceBlock9RowsPart2Item1 : case6RowOk ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock9KeysPart2Item1 : decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey) case6BEntry85 case6BEntryMem85 (by decide))

theorem case6SourceBlock9RowsPart2Item2 : case6RowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock9KeysPart2Item2 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock9RowsPart2Item3 : case6RowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock9KeysPart2Item3 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock9RowsPart2 : case6RowsForBlock9Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part2, List.all_cons, List.all_nil, case6SourceBlock9RowsPart2Item0, case6SourceBlock9RowsPart2Item1, case6SourceBlock9RowsPart2Item2, case6SourceBlock9RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart2 :
    case6RowsForBlock9Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,8,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart2Item0 (case6BoolAndTrue case6SourceBlock9KeysPart2Item1 (case6BoolAndTrue case6SourceBlock9KeysPart2Item2 (case6BoolAndTrue case6SourceBlock9KeysPart2Item3 rfl))))

theorem case6SourceBlock9RowsPart3Item0 : case6RowOk ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock9KeysPart3Item0 : decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock9RowsPart3Item1 : case6RowOk ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock9KeysPart3Item1 : decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry68 case6BEntryMem68 (by decide))

theorem case6SourceBlock9RowsPart3Item2 : case6RowOk ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock9KeysPart3Item2 : decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry72 case6BEntryMem72 (by decide))

theorem case6SourceBlock9RowsPart3Item3 : case6RowOk ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock9KeysPart3Item3 : decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry78 case6BEntryMem78 (by decide))

theorem case6SourceBlock9RowsPart3 : case6RowsForBlock9Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part3, List.all_cons, List.all_nil, case6SourceBlock9RowsPart3Item0, case6SourceBlock9RowsPart3Item1, case6SourceBlock9RowsPart3Item2, case6SourceBlock9RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart3 :
    case6RowsForBlock9Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart3Item0 (case6BoolAndTrue case6SourceBlock9KeysPart3Item1 (case6BoolAndTrue case6SourceBlock9KeysPart3Item2 (case6BoolAndTrue case6SourceBlock9KeysPart3Item3 rfl))))

private theorem case6SourceBlock9RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry86.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry69.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry70.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry73.2))) && (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry79.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry87.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry74.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry80.2)))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart4Item0 : case6RowOk ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock9KeysPart4Item0 : decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey) case6BEntry86 case6BEntryMem86 (by decide))

theorem case6SourceBlock9RowsPart4Item1 : case6RowOk ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock9KeysPart4Item1 : decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock9RowsPart4Item2 : case6RowOk ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock9KeysPart4Item2 : decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry70 case6BEntryMem70 (by decide))

theorem case6SourceBlock9RowsPart4Item3 : case6RowOk ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock9KeysPart4Item3 : decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry73 case6BEntryMem73 (by decide))

theorem case6SourceBlock9RowsPart4 : case6RowsForBlock9Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part4, List.all_cons, List.all_nil, case6SourceBlock9RowsPart4Item0, case6SourceBlock9RowsPart4Item1, case6SourceBlock9RowsPart4Item2, case6SourceBlock9RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart4 :
    case6RowsForBlock9Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,6,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart4Item0 (case6BoolAndTrue case6SourceBlock9KeysPart4Item1 (case6BoolAndTrue case6SourceBlock9KeysPart4Item2 (case6BoolAndTrue case6SourceBlock9KeysPart4Item3 rfl))))

theorem case6SourceBlock9RowsPart5Item0 : case6RowOk ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock9KeysPart5Item0 : decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry79 case6BEntryMem79 (by decide))

theorem case6SourceBlock9RowsPart5Item1 : case6RowOk ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock9KeysPart5Item1 : decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey) case6BEntry87 case6BEntryMem87 (by decide))

theorem case6SourceBlock9RowsPart5Item2 : case6RowOk ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock9KeysPart5Item2 : decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry74 case6BEntryMem74 (by decide))

theorem case6SourceBlock9RowsPart5Item3 : case6RowOk ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock9KeysPart5Item3 : decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry80 case6BEntryMem80 (by decide))

theorem case6SourceBlock9RowsPart5 : case6RowsForBlock9Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part5, List.all_cons, List.all_nil, case6SourceBlock9RowsPart5Item0, case6SourceBlock9RowsPart5Item1, case6SourceBlock9RowsPart5Item2, case6SourceBlock9RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart5 :
    case6RowsForBlock9Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,4,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart5Item0 (case6BoolAndTrue case6SourceBlock9KeysPart5Item1 (case6BoolAndTrue case6SourceBlock9KeysPart5Item2 (case6BoolAndTrue case6SourceBlock9KeysPart5Item3 rfl))))

private theorem case6SourceBlock9RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry88.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry89.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry75.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry81.2))) && (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry82.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry90.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry91.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry103.2)))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart6Item0 : case6RowOk ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock9KeysPart6Item0 : decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey) case6BEntry88 case6BEntryMem88 (by decide))

theorem case6SourceBlock9RowsPart6Item1 : case6RowOk ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock9KeysPart6Item1 : decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey) case6BEntry89 case6BEntryMem89 (by decide))

theorem case6SourceBlock9RowsPart6Item2 : case6RowOk ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock9KeysPart6Item2 : decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry75 case6BEntryMem75 (by decide))

theorem case6SourceBlock9RowsPart6Item3 : case6RowOk ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock9KeysPart6Item3 : decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry81 case6BEntryMem81 (by decide))

theorem case6SourceBlock9RowsPart6 : case6RowsForBlock9Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part6, List.all_cons, List.all_nil, case6SourceBlock9RowsPart6Item0, case6SourceBlock9RowsPart6Item1, case6SourceBlock9RowsPart6Item2, case6SourceBlock9RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart6 :
    case6RowsForBlock9Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,1,2,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,1,0,4⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart6Item0 (case6BoolAndTrue case6SourceBlock9KeysPart6Item1 (case6BoolAndTrue case6SourceBlock9KeysPart6Item2 (case6BoolAndTrue case6SourceBlock9KeysPart6Item3 rfl))))

theorem case6SourceBlock9RowsPart7Item0 : case6RowOk ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock9KeysPart7Item0 : decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry82 case6BEntryMem82 (by decide))

theorem case6SourceBlock9RowsPart7Item1 : case6RowOk ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock9KeysPart7Item1 : decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry90 case6BEntryMem90 (by decide))

theorem case6SourceBlock9RowsPart7Item2 : case6RowOk ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock9KeysPart7Item2 : decide (((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry91 case6BEntryMem91 (by decide))

theorem case6SourceBlock9RowsPart7Item3 : case6RowOk ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock9KeysPart7Item3 : decide (((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey) case6BEntry103 case6BEntryMem103 (by decide))

theorem case6SourceBlock9RowsPart7 : case6RowsForBlock9Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part7, List.all_cons, List.all_nil, case6SourceBlock9RowsPart7Item0, case6SourceBlock9RowsPart7Item1, case6SourceBlock9RowsPart7Item2, case6SourceBlock9RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart7 :
    case6RowsForBlock9Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart7Item0 (case6BoolAndTrue case6SourceBlock9KeysPart7Item1 (case6BoolAndTrue case6SourceBlock9KeysPart7Item2 (case6BoolAndTrue case6SourceBlock9KeysPart7Item3 rfl))))

private theorem case6SourceBlock9RowsPart8Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry83.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry92.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry93.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry105.2))) && (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry94.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry107.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry95.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry110.2)))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart8Item0 : case6RowOk ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).1).1).1)
theorem case6SourceBlock9KeysPart8Item0 : decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry83 case6BEntryMem83 (by decide))

theorem case6SourceBlock9RowsPart8Item1 : case6RowOk ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).1).1).2)
theorem case6SourceBlock9KeysPart8Item1 : decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry92 case6BEntryMem92 (by decide))

theorem case6SourceBlock9RowsPart8Item2 : case6RowOk ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).1).2).1)
theorem case6SourceBlock9KeysPart8Item2 : decide (((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry93 case6BEntryMem93 (by decide))

theorem case6SourceBlock9RowsPart8Item3 : case6RowOk ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).1).2).2)
theorem case6SourceBlock9KeysPart8Item3 : decide (((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey) case6BEntry105 case6BEntryMem105 (by decide))

theorem case6SourceBlock9RowsPart8 : case6RowsForBlock9Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part8, List.all_cons, List.all_nil, case6SourceBlock9RowsPart8Item0, case6SourceBlock9RowsPart8Item1, case6SourceBlock9RowsPart8Item2, case6SourceBlock9RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart8 :
    case6RowsForBlock9Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart8Item0 (case6BoolAndTrue case6SourceBlock9KeysPart8Item1 (case6BoolAndTrue case6SourceBlock9KeysPart8Item2 (case6BoolAndTrue case6SourceBlock9KeysPart8Item3 rfl))))

theorem case6SourceBlock9RowsPart9Item0 : case6RowOk ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).2).1).1)
theorem case6SourceBlock9KeysPart9Item0 : decide (((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry94 case6BEntryMem94 (by decide))

theorem case6SourceBlock9RowsPart9Item1 : case6RowOk ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).2).1).2)
theorem case6SourceBlock9KeysPart9Item1 : decide (((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey) case6BEntry107 case6BEntryMem107 (by decide))

theorem case6SourceBlock9RowsPart9Item2 : case6RowOk ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock9KeysPart9Item2 : decide (((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry95 case6BEntryMem95 (by decide))

theorem case6SourceBlock9RowsPart9Item3 : case6RowOk ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock9KeysPart9Item3 : decide (((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry110 case6BEntryMem110 (by decide))

theorem case6SourceBlock9RowsPart9 : case6RowsForBlock9Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part9, List.all_cons, List.all_nil, case6SourceBlock9RowsPart9Item0, case6SourceBlock9RowsPart9Item1, case6SourceBlock9RowsPart9Item2, case6SourceBlock9RowsPart9Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart9 :
    case6RowsForBlock9Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,2,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart9Item0 (case6BoolAndTrue case6SourceBlock9KeysPart9Item1 (case6BoolAndTrue case6SourceBlock9KeysPart9Item2 (case6BoolAndTrue case6SourceBlock9KeysPart9Item3 rfl))))

private theorem case6SourceBlock9RowsPart10Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry111.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry113.2)) && ((sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry76.2) && (sparseRow (case6LookupBlock case6BlockCache 9) case6BEntry84.2))) = true := by decide +kernel

theorem case6SourceBlock9RowsPart10Item0 : case6RowOk ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart10Item0_batch).1).1)
theorem case6SourceBlock9KeysPart10Item0 : decide (((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey) case6BEntry111 case6BEntryMem111 (by decide))

theorem case6SourceBlock9RowsPart10Item1 : case6RowOk ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart10Item0_batch).1).2)
theorem case6SourceBlock9KeysPart10Item1 : decide (((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey) case6BEntry113 case6BEntryMem113 (by decide))

theorem case6SourceBlock9RowsPart10Item2 : case6RowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart10Item0_batch).2).1)
theorem case6SourceBlock9KeysPart10Item2 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry76 case6BEntryMem76 (by decide))

theorem case6SourceBlock9RowsPart10Item3 : case6RowOk ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock9RowsPart10Item0_batch).2).2)
theorem case6SourceBlock9KeysPart10Item3 : decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry84 case6BEntryMem84 (by decide))

theorem case6SourceBlock9RowsPart10 : case6RowsForBlock9Part10.all case6RowOk = true := by
  simp only [case6RowsForBlock9Part10, List.all_cons, List.all_nil, case6SourceBlock9RowsPart10Item0, case6SourceBlock9RowsPart10Item1, case6SourceBlock9RowsPart10Item2, case6SourceBlock9RowsPart10Item3, Bool.true_and]

theorem case6SourceBlock9KeysPart10 :
    case6RowsForBlock9Part10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((9,⟨1,1,1,3,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,1,3,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((9,⟨1,1,2,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock9KeysPart10Item0 (case6BoolAndTrue case6SourceBlock9KeysPart10Item1 (case6BoolAndTrue case6SourceBlock9KeysPart10Item2 (case6BoolAndTrue case6SourceBlock9KeysPart10Item3 rfl))))

theorem case6SourceBlock9Rows :
    case6RangeCheck case6ActualBlockRowsOK 9 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock9.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock9RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock9RowsPart0 p hp

theorem case6SourceBlock9Keys :
    case6RangeCheck case6ActualBlockKeysOK 9 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock9 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock9KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock9KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock10Enum :
    case6RangeCheck case6RowBlockCheck 10 1 = true :=
  case6BoundedRows_check 10 (by decide +kernel)

private theorem case6SourceBlock10RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry6.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry7.2)))) = true := by decide +kernel

theorem case6SourceBlock10RowsPart0Item0 : case6RowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock10KeysPart0Item0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock10RowsPart0Item1 : case6RowOk ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock10KeysPart0Item1 : decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock10RowsPart0Item2 : case6RowOk ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock10KeysPart0Item2 : decide (((10,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock10RowsPart0Item3 : case6RowOk ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock10KeysPart0Item3 : decide (((10,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock10RowsPart0 : case6RowsForBlock10Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part0, List.all_cons, List.all_nil, case6SourceBlock10RowsPart0Item0, case6SourceBlock10RowsPart0Item1, case6SourceBlock10RowsPart0Item2, case6SourceBlock10RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart0 :
    case6RowsForBlock10Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart0Item0 (case6BoolAndTrue case6SourceBlock10KeysPart0Item1 (case6BoolAndTrue case6SourceBlock10KeysPart0Item2 (case6BoolAndTrue case6SourceBlock10KeysPart0Item3 rfl))))

theorem case6SourceBlock10RowsPart1Item0 : case6RowOk ((10,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock10KeysPart1Item0 : decide (((10,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock10RowsPart1Item1 : case6RowOk ((10,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock10KeysPart1Item1 : decide (((10,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock10RowsPart1Item2 : case6RowOk ((10,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock10KeysPart1Item2 : decide (((10,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey) case6BEntry6 case6BEntryMem6 (by decide))

theorem case6SourceBlock10RowsPart1Item3 : case6RowOk ((10,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock10KeysPart1Item3 : decide (((10,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey) case6BEntry7 case6BEntryMem7 (by decide))

theorem case6SourceBlock10RowsPart1 : case6RowsForBlock10Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part1, List.all_cons, List.all_nil, case6SourceBlock10RowsPart1Item0, case6SourceBlock10RowsPart1Item1, case6SourceBlock10RowsPart1Item2, case6SourceBlock10RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart1 :
    case6RowsForBlock10Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,6,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,7,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart1Item0 (case6BoolAndTrue case6SourceBlock10KeysPart1Item1 (case6BoolAndTrue case6SourceBlock10KeysPart1Item2 (case6BoolAndTrue case6SourceBlock10KeysPart1Item3 rfl))))

private theorem case6SourceBlock10RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry11.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry13.2))) && (((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry14.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry15.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry19.2)))) = true := by decide +kernel

theorem case6SourceBlock10RowsPart2Item0 : case6RowOk ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock10KeysPart2Item0 : decide (((10,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock10RowsPart2Item1 : case6RowOk ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock10KeysPart2Item1 : decide (((10,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock10RowsPart2Item2 : case6RowOk ((10,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock10KeysPart2Item2 : decide (((10,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock10RowsPart2Item3 : case6RowOk ((10,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock10KeysPart2Item3 : decide (((10,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock10RowsPart2 : case6RowsForBlock10Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part2, List.all_cons, List.all_nil, case6SourceBlock10RowsPart2Item0, case6SourceBlock10RowsPart2Item1, case6SourceBlock10RowsPart2Item2, case6SourceBlock10RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart2 :
    case6RowsForBlock10Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart2Item0 (case6BoolAndTrue case6SourceBlock10KeysPart2Item1 (case6BoolAndTrue case6SourceBlock10KeysPart2Item2 (case6BoolAndTrue case6SourceBlock10KeysPart2Item3 rfl))))

theorem case6SourceBlock10RowsPart3Item0 : case6RowOk ((10,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock10KeysPart3Item0 : decide (((10,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey) case6BEntry14 case6BEntryMem14 (by decide))

theorem case6SourceBlock10RowsPart3Item1 : case6RowOk ((10,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock10KeysPart3Item1 : decide (((10,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey) case6BEntry15 case6BEntryMem15 (by decide))

theorem case6SourceBlock10RowsPart3Item2 : case6RowOk ((10,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock10KeysPart3Item2 : decide (((10,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock10RowsPart3Item3 : case6RowOk ((10,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock10KeysPart3Item3 : decide (((10,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock10RowsPart3 : case6RowsForBlock10Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part3, List.all_cons, List.all_nil, case6SourceBlock10RowsPart3Item0, case6SourceBlock10RowsPart3Item1, case6SourceBlock10RowsPart3Item2, case6SourceBlock10RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart3 :
    case6RowsForBlock10Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,4,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,5,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart3Item0 (case6BoolAndTrue case6SourceBlock10KeysPart3Item1 (case6BoolAndTrue case6SourceBlock10KeysPart3Item2 (case6BoolAndTrue case6SourceBlock10KeysPart3Item3 rfl))))

private theorem case6SourceBlock10RowsPart4Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry20.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry21.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry24.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry25.2))) && (((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry31.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry32.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry33.2)))) = true := by decide +kernel

theorem case6SourceBlock10RowsPart4Item0 : case6RowOk ((10,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).1).1).1)
theorem case6SourceBlock10KeysPart4Item0 : decide (((10,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey) case6BEntry20 case6BEntryMem20 (by decide))

theorem case6SourceBlock10RowsPart4Item1 : case6RowOk ((10,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).1).1).2)
theorem case6SourceBlock10KeysPart4Item1 : decide (((10,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey) case6BEntry21 case6BEntryMem21 (by decide))

theorem case6SourceBlock10RowsPart4Item2 : case6RowOk ((10,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock10KeysPart4Item2 : decide (((10,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey) case6BEntry24 case6BEntryMem24 (by decide))

theorem case6SourceBlock10RowsPart4Item3 : case6RowOk ((10,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock10KeysPart4Item3 : decide (((10,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey) case6BEntry25 case6BEntryMem25 (by decide))

theorem case6SourceBlock10RowsPart4 : case6RowsForBlock10Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part4, List.all_cons, List.all_nil, case6SourceBlock10RowsPart4Item0, case6SourceBlock10RowsPart4Item1, case6SourceBlock10RowsPart4Item2, case6SourceBlock10RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart4 :
    case6RowsForBlock10Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,1,2,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,3,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,0,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,1,1,3⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart4Item0 (case6BoolAndTrue case6SourceBlock10KeysPart4Item1 (case6BoolAndTrue case6SourceBlock10KeysPart4Item2 (case6BoolAndTrue case6SourceBlock10KeysPart4Item3 rfl))))

theorem case6SourceBlock10RowsPart5Item0 : case6RowOk ((10,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).2).1).1)
theorem case6SourceBlock10KeysPart5Item0 : decide (((10,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock10RowsPart5Item1 : case6RowOk ((10,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).2).1).2)
theorem case6SourceBlock10KeysPart5Item1 : decide (((10,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey) case6BEntry31 case6BEntryMem31 (by decide))

theorem case6SourceBlock10RowsPart5Item2 : case6RowOk ((10,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock10KeysPart5Item2 : decide (((10,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey) case6BEntry32 case6BEntryMem32 (by decide))

theorem case6SourceBlock10RowsPart5Item3 : case6RowOk ((10,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock10KeysPart5Item3 : decide (((10,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey) case6BEntry33 case6BEntryMem33 (by decide))

theorem case6SourceBlock10RowsPart5 : case6RowsForBlock10Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part5, List.all_cons, List.all_nil, case6SourceBlock10RowsPart5Item0, case6SourceBlock10RowsPart5Item1, case6SourceBlock10RowsPart5Item2, case6SourceBlock10RowsPart5Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart5 :
    case6RowsForBlock10Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart5Item0 (case6BoolAndTrue case6SourceBlock10KeysPart5Item1 (case6BoolAndTrue case6SourceBlock10KeysPart5Item2 (case6BoolAndTrue case6SourceBlock10KeysPart5Item3 rfl))))

private theorem case6SourceBlock10RowsPart6Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry34.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry37.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry38.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry39.2))) && (((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry42.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry46.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry47.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry59.2)))) = true := by decide +kernel

theorem case6SourceBlock10RowsPart6Item0 : case6RowOk ((10,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).1).1).1)
theorem case6SourceBlock10KeysPart6Item0 : decide (((10,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey) case6BEntry34 case6BEntryMem34 (by decide))

theorem case6SourceBlock10RowsPart6Item1 : case6RowOk ((10,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).1).1).2)
theorem case6SourceBlock10KeysPart6Item1 : decide (((10,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey) case6BEntry37 case6BEntryMem37 (by decide))

theorem case6SourceBlock10RowsPart6Item2 : case6RowOk ((10,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).1).2).1)
theorem case6SourceBlock10KeysPart6Item2 : decide (((10,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey) case6BEntry38 case6BEntryMem38 (by decide))

theorem case6SourceBlock10RowsPart6Item3 : case6RowOk ((10,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).1).2).2)
theorem case6SourceBlock10KeysPart6Item3 : decide (((10,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey) case6BEntry39 case6BEntryMem39 (by decide))

theorem case6SourceBlock10RowsPart6 : case6RowsForBlock10Part6.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part6, List.all_cons, List.all_nil, case6SourceBlock10RowsPart6Item0, case6SourceBlock10RowsPart6Item1, case6SourceBlock10RowsPart6Item2, case6SourceBlock10RowsPart6Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart6 :
    case6RowsForBlock10Part6.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,2,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,2,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart6Item0 (case6BoolAndTrue case6SourceBlock10KeysPart6Item1 (case6BoolAndTrue case6SourceBlock10KeysPart6Item2 (case6BoolAndTrue case6SourceBlock10KeysPart6Item3 rfl))))

theorem case6SourceBlock10RowsPart7Item0 : case6RowOk ((10,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).2).1).1)
theorem case6SourceBlock10KeysPart7Item0 : decide (((10,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey) case6BEntry42 case6BEntryMem42 (by decide))

theorem case6SourceBlock10RowsPart7Item1 : case6RowOk ((10,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).2).1).2)
theorem case6SourceBlock10KeysPart7Item1 : decide (((10,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey) case6BEntry46 case6BEntryMem46 (by decide))

theorem case6SourceBlock10RowsPart7Item2 : case6RowOk ((10,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).2).2).1)
theorem case6SourceBlock10KeysPart7Item2 : decide (((10,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey) case6BEntry47 case6BEntryMem47 (by decide))

theorem case6SourceBlock10RowsPart7Item3 : case6RowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart6Item0_batch).2).2).2)
theorem case6SourceBlock10KeysPart7Item3 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock10RowsPart7 : case6RowsForBlock10Part7.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part7, List.all_cons, List.all_nil, case6SourceBlock10RowsPart7Item0, case6SourceBlock10RowsPart7Item1, case6SourceBlock10RowsPart7Item2, case6SourceBlock10RowsPart7Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart7 :
    case6RowsForBlock10Part7.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,0,1,2,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,3,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,0,1,3,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart7Item0 (case6BoolAndTrue case6SourceBlock10KeysPart7Item1 (case6BoolAndTrue case6SourceBlock10KeysPart7Item2 (case6BoolAndTrue case6SourceBlock10KeysPart7Item3 rfl))))

private theorem case6SourceBlock10RowsPart8Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry61.2)) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry62.2) && ((sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry65.2) && (sparseRow (case6LookupBlock case6BlockCache 10) case6BEntry66.2)))) = true := by decide +kernel

theorem case6SourceBlock10RowsPart8Item0 : case6RowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart8Item0_batch).1).1)
theorem case6SourceBlock10KeysPart8Item0 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock10RowsPart8Item1 : case6RowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart8Item0_batch).1).2)
theorem case6SourceBlock10KeysPart8Item1 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock10RowsPart8Item2 : case6RowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart8Item0_batch).2).1)
theorem case6SourceBlock10KeysPart8Item2 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock10RowsPart8Item3 : case6RowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart8Item0_batch).2).2).1)
theorem case6SourceBlock10KeysPart8Item3 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock10RowsPart8 : case6RowsForBlock10Part8.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part8, List.all_cons, List.all_nil, case6SourceBlock10RowsPart8Item0, case6SourceBlock10RowsPart8Item1, case6SourceBlock10RowsPart8Item2, case6SourceBlock10RowsPart8Item3, Bool.true_and]

theorem case6SourceBlock10KeysPart8 :
    case6RowsForBlock10Part8.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart8Item0 (case6BoolAndTrue case6SourceBlock10KeysPart8Item1 (case6BoolAndTrue case6SourceBlock10KeysPart8Item2 (case6BoolAndTrue case6SourceBlock10KeysPart8Item3 rfl))))

theorem case6SourceBlock10RowsPart9Item0 : case6RowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock10RowsPart8Item0_batch).2).2).2)
theorem case6SourceBlock10KeysPart9Item0 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((10,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock10RowsPart9 : case6RowsForBlock10Part9.all case6RowOk = true := by
  simp only [case6RowsForBlock10Part9, List.all_cons, List.all_nil, case6SourceBlock10RowsPart9Item0, Bool.true_and]

theorem case6SourceBlock10KeysPart9 :
    case6RowsForBlock10Part9.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true) = true
  exact (case6BoolAndTrue case6SourceBlock10KeysPart9Item0 rfl)

theorem case6SourceBlock10Rows :
    case6RangeCheck case6ActualBlockRowsOK 10 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock10.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock10 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock10RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock10RowsPart0 p hp

theorem case6SourceBlock10Keys :
    case6RangeCheck case6ActualBlockKeysOK 10 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock10.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock10 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock10KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock10KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6SourceBlock11Enum :
    case6RangeCheck case6RowBlockCheck 11 1 = true :=
  case6BoundedRows_check 11 (by decide +kernel)

private theorem case6SourceBlock11RowsPart0Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry0.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry1.2)) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry2.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry3.2))) && (((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry4.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry5.2)) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry10.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry11.2)))) = true := by decide +kernel

theorem case6SourceBlock11RowsPart0Item0 : case6RowOk ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).1).1).1)
theorem case6SourceBlock11KeysPart0Item0 : decide (((11,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry0 case6BEntryMem0 (by decide))

theorem case6SourceBlock11RowsPart0Item1 : case6RowOk ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).1).1).2)
theorem case6SourceBlock11KeysPart0Item1 : decide (((11,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry1 case6BEntryMem1 (by decide))

theorem case6SourceBlock11RowsPart0Item2 : case6RowOk ((11,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).1).2).1)
theorem case6SourceBlock11KeysPart0Item2 : decide (((11,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry2 case6BEntryMem2 (by decide))

theorem case6SourceBlock11RowsPart0Item3 : case6RowOk ((11,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).1).2).2)
theorem case6SourceBlock11KeysPart0Item3 : decide (((11,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry3 case6BEntryMem3 (by decide))

theorem case6SourceBlock11RowsPart0 : case6RowsForBlock11Part0.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part0, List.all_cons, List.all_nil, case6SourceBlock11RowsPart0Item0, case6SourceBlock11RowsPart0Item1, case6SourceBlock11RowsPart0Item2, case6SourceBlock11RowsPart0Item3, Bool.true_and]

theorem case6SourceBlock11KeysPart0 :
    case6RowsForBlock11Part0.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,0,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart0Item0 (case6BoolAndTrue case6SourceBlock11KeysPart0Item1 (case6BoolAndTrue case6SourceBlock11KeysPart0Item2 (case6BoolAndTrue case6SourceBlock11KeysPart0Item3 rfl))))

theorem case6SourceBlock11RowsPart1Item0 : case6RowOk ((11,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).2).1).1)
theorem case6SourceBlock11KeysPart1Item0 : decide (((11,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry4 case6BEntryMem4 (by decide))

theorem case6SourceBlock11RowsPart1Item1 : case6RowOk ((11,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).2).1).2)
theorem case6SourceBlock11KeysPart1Item1 : decide (((11,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey) case6BEntry5 case6BEntryMem5 (by decide))

theorem case6SourceBlock11RowsPart1Item2 : case6RowOk ((11,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).2).2).1)
theorem case6SourceBlock11KeysPart1Item2 : decide (((11,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry10 case6BEntryMem10 (by decide))

theorem case6SourceBlock11RowsPart1Item3 : case6RowOk ((11,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart0Item0_batch).2).2).2)
theorem case6SourceBlock11KeysPart1Item3 : decide (((11,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry11 case6BEntryMem11 (by decide))

theorem case6SourceBlock11RowsPart1 : case6RowsForBlock11Part1.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part1, List.all_cons, List.all_nil, case6SourceBlock11RowsPart1Item0, case6SourceBlock11RowsPart1Item1, case6SourceBlock11RowsPart1Item2, case6SourceBlock11RowsPart1Item3, Bool.true_and]

theorem case6SourceBlock11KeysPart1 :
    case6RowsForBlock11Part1.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,0,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,5,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart1Item0 (case6BoolAndTrue case6SourceBlock11KeysPart1Item1 (case6BoolAndTrue case6SourceBlock11KeysPart1Item2 (case6BoolAndTrue case6SourceBlock11KeysPart1Item3 rfl))))

private theorem case6SourceBlock11RowsPart2Item0_batch :
    ((((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry12.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry13.2)) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry18.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry19.2))) && (((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry30.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry59.2)) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry60.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry61.2)))) = true := by decide +kernel

theorem case6SourceBlock11RowsPart2Item0 : case6RowOk ((11,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).1).1).1)
theorem case6SourceBlock11KeysPart2Item0 : decide (((11,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry12 case6BEntryMem12 (by decide))

theorem case6SourceBlock11RowsPart2Item1 : case6RowOk ((11,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).1).1).2)
theorem case6SourceBlock11KeysPart2Item1 : decide (((11,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey) case6BEntry13 case6BEntryMem13 (by decide))

theorem case6SourceBlock11RowsPart2Item2 : case6RowOk ((11,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).1).2).1)
theorem case6SourceBlock11KeysPart2Item2 : decide (((11,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry18 case6BEntryMem18 (by decide))

theorem case6SourceBlock11RowsPart2Item3 : case6RowOk ((11,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).1).2).2)
theorem case6SourceBlock11KeysPart2Item3 : decide (((11,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey) case6BEntry19 case6BEntryMem19 (by decide))

theorem case6SourceBlock11RowsPart2 : case6RowsForBlock11Part2.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part2, List.all_cons, List.all_nil, case6SourceBlock11RowsPart2Item0, case6SourceBlock11RowsPart2Item1, case6SourceBlock11RowsPart2Item2, case6SourceBlock11RowsPart2Item3, Bool.true_and]

theorem case6SourceBlock11KeysPart2 :
    case6RowsForBlock11Part2.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,0,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,3,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,0,1,1,1,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart2Item0 (case6BoolAndTrue case6SourceBlock11KeysPart2Item1 (case6BoolAndTrue case6SourceBlock11KeysPart2Item2 (case6BoolAndTrue case6SourceBlock11KeysPart2Item3 rfl))))

theorem case6SourceBlock11RowsPart3Item0 : case6RowOk ((11,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).2).1).1)
theorem case6SourceBlock11KeysPart3Item0 : decide (((11,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey) case6BEntry30 case6BEntryMem30 (by decide))

theorem case6SourceBlock11RowsPart3Item1 : case6RowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).2).1).2)
theorem case6SourceBlock11KeysPart3Item1 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey) case6BEntry59 case6BEntryMem59 (by decide))

theorem case6SourceBlock11RowsPart3Item2 : case6RowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).2).2).1)
theorem case6SourceBlock11KeysPart3Item2 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey) case6BEntry60 case6BEntryMem60 (by decide))

theorem case6SourceBlock11RowsPart3Item3 : case6RowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart2Item0_batch).2).2).2)
theorem case6SourceBlock11KeysPart3Item3 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey) case6BEntry61 case6BEntryMem61 (by decide))

theorem case6SourceBlock11RowsPart3 : case6RowsForBlock11Part3.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part3, List.all_cons, List.all_nil, case6SourceBlock11RowsPart3Item0, case6SourceBlock11RowsPart3Item1, case6SourceBlock11RowsPart3Item2, case6SourceBlock11RowsPart3Item3, Bool.true_and]

theorem case6SourceBlock11KeysPart3 :
    case6RowsForBlock11Part3.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,0,1,2,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart3Item0 (case6BoolAndTrue case6SourceBlock11KeysPart3Item1 (case6BoolAndTrue case6SourceBlock11KeysPart3Item2 (case6BoolAndTrue case6SourceBlock11KeysPart3Item3 rfl))))

private theorem case6SourceBlock11RowsPart4Item0_batch :
    (((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry62.2) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry63.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry65.2))) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry66.2) && ((sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry67.2) && (sparseRow (case6LookupBlock case6BlockCache 11) case6BEntry69.2)))) = true := by decide +kernel

theorem case6SourceBlock11RowsPart4Item0 : case6RowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).1).1)
theorem case6SourceBlock11KeysPart4Item0 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey) case6BEntry62 case6BEntryMem62 (by decide))

theorem case6SourceBlock11RowsPart4Item1 : case6RowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).1).2).1)
theorem case6SourceBlock11KeysPart4Item1 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey) case6BEntry63 case6BEntryMem63 (by decide))

theorem case6SourceBlock11RowsPart4Item2 : case6RowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).1).2).2)
theorem case6SourceBlock11KeysPart4Item2 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey) case6BEntry65 case6BEntryMem65 (by decide))

theorem case6SourceBlock11RowsPart4Item3 : case6RowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).2).1)
theorem case6SourceBlock11KeysPart4Item3 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey) case6BEntry66 case6BEntryMem66 (by decide))

theorem case6SourceBlock11RowsPart4 : case6RowsForBlock11Part4.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part4, List.all_cons, List.all_nil, case6SourceBlock11RowsPart4Item0, case6SourceBlock11RowsPart4Item1, case6SourceBlock11RowsPart4Item2, case6SourceBlock11RowsPart4Item3, Bool.true_and]

theorem case6SourceBlock11KeysPart4 :
    case6RowsForBlock11Part4.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)))) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart4Item0 (case6BoolAndTrue case6SourceBlock11KeysPart4Item1 (case6BoolAndTrue case6SourceBlock11KeysPart4Item2 (case6BoolAndTrue case6SourceBlock11KeysPart4Item3 rfl))))

theorem case6SourceBlock11RowsPart5Item0 : case6RowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).2).2).1)
theorem case6SourceBlock11KeysPart5Item0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey) case6BEntry67 case6BEntryMem67 (by decide))

theorem case6SourceBlock11RowsPart5Item1 : case6RowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) = true :=
  case6RowOK_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case6SourceBlock11RowsPart4Item0_batch).2).2).2)
theorem case6SourceBlock11KeysPart5Item1 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) = true :=
  decide_eq_true (case6RowKeyMem_of_entry ((11,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey) case6BEntry69 case6BEntryMem69 (by decide))

theorem case6SourceBlock11RowsPart5 : case6RowsForBlock11Part5.all case6RowOk = true := by
  simp only [case6RowsForBlock11Part5, List.all_cons, List.all_nil, case6SourceBlock11RowsPart5Item0, case6SourceBlock11RowsPart5Item1, Bool.true_and]

theorem case6SourceBlock11KeysPart5 :
    case6RowsForBlock11Part5.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true := by
  change (decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && (decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × Case6RowKey).2 ∈ case6BTable.map Prod.fst) && true)) = true
  exact (case6BoolAndTrue case6SourceBlock11KeysPart5Item0 (case6BoolAndTrue case6SourceBlock11KeysPart5Item1 rfl))

theorem case6SourceBlock11Rows :
    case6RangeCheck case6ActualBlockRowsOK 11 1 = true := by
  apply case6RangeCheck_one
  change (case6RowsForBlock11.all case6RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock11RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock11RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock11RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock11RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock11RowsPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock11RowsPart0 p hp

theorem case6SourceBlock11Keys :
    case6RangeCheck case6ActualBlockKeysOK 11 1 = true := by
  apply case6RangeCheck_one
  change case6RowsForBlock11.all (fun p => decide (p.2 ∈ case6BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case6RowsForBlock11 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case6SourceBlock11KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case6SourceBlock11KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case6SourceBlock11KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case6SourceBlock11KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case6SourceBlock11KeysPart1 p hPart1
  exact List.all_eq_true.mp case6SourceBlock11KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
