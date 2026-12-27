module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock6Enum :
    case5RangeCheck case5RowBlockCheck 6 1 = true :=
  case5BoundedRows_check 6 (by decide +kernel)

private theorem case5SourceBlock6RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart0Item0 : case5RowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart0Item0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock6RowsPart0Item1 : case5RowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart0Item1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock6RowsPart0Item2 : case5RowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart0Item2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock6RowsPart0Item3 : case5RowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart0Item3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock6RowsPart0 : case5RowsForBlock6Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part0, List.all_cons, List.all_nil, case5SourceBlock6RowsPart0Item0, case5SourceBlock6RowsPart0Item1, case5SourceBlock6RowsPart0Item2, case5SourceBlock6RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart0 :
    case5RowsForBlock6Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart0Item0 (case5BoolAndTrue case5SourceBlock6KeysPart0Item1 (case5BoolAndTrue case5SourceBlock6KeysPart0Item2 (case5BoolAndTrue case5SourceBlock6KeysPart0Item3 rfl))))

theorem case5SourceBlock6RowsPart1Item0 : case5RowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart1Item0 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock6RowsPart1Item1 : case5RowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart1Item1 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock6RowsPart1Item2 : case5RowOk ((6,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart1Item2 : decide (((6,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock6RowsPart1Item3 : case5RowOk ((6,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart1Item3 : decide (((6,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock6RowsPart1 : case5RowsForBlock6Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part1, List.all_cons, List.all_nil, case5SourceBlock6RowsPart1Item0, case5SourceBlock6RowsPart1Item1, case5SourceBlock6RowsPart1Item2, case5SourceBlock6RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart1 :
    case5RowsForBlock6Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart1Item0 (case5BoolAndTrue case5SourceBlock6KeysPart1Item1 (case5BoolAndTrue case5SourceBlock6KeysPart1Item2 (case5BoolAndTrue case5SourceBlock6KeysPart1Item3 rfl))))

private theorem case5SourceBlock6RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry116.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry129.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry146.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry93.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry95.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry103.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart2Item0 : case5RowOk ((6,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart2Item0 : decide (((6,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116 (by decide))

theorem case5SourceBlock6RowsPart2Item1 : case5RowOk ((6,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry129 case5BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart2Item1 : decide (((6,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry129 case5BEntryMem129 (by decide))

theorem case5SourceBlock6RowsPart2Item2 : case5RowOk ((6,⟨1,1,1,1,10,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry146 case5BEntryMem146
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart2Item2 : decide (((6,⟨1,1,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry146 case5BEntryMem146 (by decide))

theorem case5SourceBlock6RowsPart2Item3 : case5RowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart2Item3 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock6RowsPart2 : case5RowsForBlock6Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part2, List.all_cons, List.all_nil, case5SourceBlock6RowsPart2Item0, case5SourceBlock6RowsPart2Item1, case5SourceBlock6RowsPart2Item2, case5SourceBlock6RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart2 :
    case5RowsForBlock6Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart2Item0 (case5BoolAndTrue case5SourceBlock6KeysPart2Item1 (case5BoolAndTrue case5SourceBlock6KeysPart2Item2 (case5BoolAndTrue case5SourceBlock6KeysPart2Item3 rfl))))

theorem case5SourceBlock6RowsPart3Item0 : case5RowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart3Item0 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock6RowsPart3Item1 : case5RowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart3Item1 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock6RowsPart3Item2 : case5RowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart3Item2 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock6RowsPart3Item3 : case5RowOk ((6,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart3Item3 : decide (((6,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock6RowsPart3 : case5RowsForBlock6Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part3, List.all_cons, List.all_nil, case5SourceBlock6RowsPart3Item0, case5SourceBlock6RowsPart3Item1, case5SourceBlock6RowsPart3Item2, case5SourceBlock6RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart3 :
    case5RowsForBlock6Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart3Item0 (case5BoolAndTrue case5SourceBlock6KeysPart3Item1 (case5BoolAndTrue case5SourceBlock6KeysPart3Item2 (case5BoolAndTrue case5SourceBlock6KeysPart3Item3 rfl))))

private theorem case5SourceBlock6RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry109.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry117.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry130.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry147.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry110.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart4Item0 : case5RowOk ((6,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart4Item0 : decide (((6,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock6RowsPart4Item1 : case5RowOk ((6,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart4Item1 : decide (((6,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117 (by decide))

theorem case5SourceBlock6RowsPart4Item2 : case5RowOk ((6,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry130 case5BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart4Item2 : decide (((6,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry130 case5BEntryMem130 (by decide))

theorem case5SourceBlock6RowsPart4Item3 : case5RowOk ((6,⟨1,1,1,1,8,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry147 case5BEntryMem147
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart4Item3 : decide (((6,⟨1,1,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry147 case5BEntryMem147 (by decide))

theorem case5SourceBlock6RowsPart4 : case5RowsForBlock6Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part4, List.all_cons, List.all_nil, case5SourceBlock6RowsPart4Item0, case5SourceBlock6RowsPart4Item1, case5SourceBlock6RowsPart4Item2, case5SourceBlock6RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart4 :
    case5RowsForBlock6Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart4Item0 (case5BoolAndTrue case5SourceBlock6KeysPart4Item1 (case5BoolAndTrue case5SourceBlock6KeysPart4Item2 (case5BoolAndTrue case5SourceBlock6KeysPart4Item3 rfl))))

theorem case5SourceBlock6RowsPart5Item0 : case5RowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart5Item0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock6RowsPart5Item1 : case5RowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart5Item1 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock6RowsPart5Item2 : case5RowOk ((6,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart5Item2 : decide (((6,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock6RowsPart5Item3 : case5RowOk ((6,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart5Item3 : decide (((6,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock6RowsPart5 : case5RowsForBlock6Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part5, List.all_cons, List.all_nil, case5SourceBlock6RowsPart5Item0, case5SourceBlock6RowsPart5Item1, case5SourceBlock6RowsPart5Item2, case5SourceBlock6RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart5 :
    case5RowsForBlock6Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart5Item0 (case5BoolAndTrue case5SourceBlock6KeysPart5Item1 (case5BoolAndTrue case5SourceBlock6KeysPart5Item2 (case5BoolAndTrue case5SourceBlock6KeysPart5Item3 rfl))))

private theorem case5SourceBlock6RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry118.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry131.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry148.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry105.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry111.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry119.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry132.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry149.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart6Item0 : case5RowOk ((6,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart6Item0 : decide (((6,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118 (by decide))

theorem case5SourceBlock6RowsPart6Item1 : case5RowOk ((6,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry131 case5BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart6Item1 : decide (((6,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry131 case5BEntryMem131 (by decide))

theorem case5SourceBlock6RowsPart6Item2 : case5RowOk ((6,⟨1,1,1,1,6,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry148 case5BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart6Item2 : decide (((6,⟨1,1,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry148 case5BEntryMem148 (by decide))

theorem case5SourceBlock6RowsPart6Item3 : case5RowOk ((6,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart6Item3 : decide (((6,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock6RowsPart6 : case5RowsForBlock6Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part6, List.all_cons, List.all_nil, case5SourceBlock6RowsPart6Item0, case5SourceBlock6RowsPart6Item1, case5SourceBlock6RowsPart6Item2, case5SourceBlock6RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart6 :
    case5RowsForBlock6Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart6Item0 (case5BoolAndTrue case5SourceBlock6KeysPart6Item1 (case5BoolAndTrue case5SourceBlock6KeysPart6Item2 (case5BoolAndTrue case5SourceBlock6KeysPart6Item3 rfl))))

theorem case5SourceBlock6RowsPart7Item0 : case5RowOk ((6,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart7Item0 : decide (((6,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock6RowsPart7Item1 : case5RowOk ((6,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart7Item1 : decide (((6,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119 (by decide))

theorem case5SourceBlock6RowsPart7Item2 : case5RowOk ((6,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry132 case5BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart7Item2 : decide (((6,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry132 case5BEntryMem132 (by decide))

theorem case5SourceBlock6RowsPart7Item3 : case5RowOk ((6,⟨1,1,1,1,4,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry149 case5BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart7Item3 : decide (((6,⟨1,1,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry149 case5BEntryMem149 (by decide))

theorem case5SourceBlock6RowsPart7 : case5RowsForBlock6Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part7, List.all_cons, List.all_nil, case5SourceBlock6RowsPart7Item0, case5SourceBlock6RowsPart7Item1, case5SourceBlock6RowsPart7Item2, case5SourceBlock6RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart7 :
    case5RowsForBlock6Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart7Item0 (case5BoolAndTrue case5SourceBlock6KeysPart7Item1 (case5BoolAndTrue case5SourceBlock6KeysPart7Item2 (case5BoolAndTrue case5SourceBlock6KeysPart7Item3 rfl))))

private theorem case5SourceBlock6RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry120.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry133.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry150.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry151.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry113.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry122.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart8Item0 : case5RowOk ((6,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart8Item0 : decide (((6,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120 (by decide))

theorem case5SourceBlock6RowsPart8Item1 : case5RowOk ((6,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry133 case5BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart8Item1 : decide (((6,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry133 case5BEntryMem133 (by decide))

theorem case5SourceBlock6RowsPart8Item2 : case5RowOk ((6,⟨1,1,1,1,2,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry150 case5BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart8Item2 : decide (((6,⟨1,1,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry150 case5BEntryMem150 (by decide))

theorem case5SourceBlock6RowsPart8Item3 : case5RowOk ((6,⟨1,1,1,1,0,5⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry151 case5BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart8Item3 : decide (((6,⟨1,1,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry151 case5BEntryMem151 (by decide))

theorem case5SourceBlock6RowsPart8 : case5RowsForBlock6Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part8, List.all_cons, List.all_nil, case5SourceBlock6RowsPart8Item0, case5SourceBlock6RowsPart8Item1, case5SourceBlock6RowsPart8Item2, case5SourceBlock6RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart8 :
    case5RowsForBlock6Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart8Item0 (case5BoolAndTrue case5SourceBlock6KeysPart8Item1 (case5BoolAndTrue case5SourceBlock6KeysPart8Item2 (case5BoolAndTrue case5SourceBlock6KeysPart8Item3 rfl))))

theorem case5SourceBlock6RowsPart9Item0 : case5RowOk ((6,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart9Item0 : decide (((6,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock6RowsPart9Item1 : case5RowOk ((6,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart9Item1 : decide (((6,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock6RowsPart9Item2 : case5RowOk ((6,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart9Item2 : decide (((6,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock6RowsPart9Item3 : case5RowOk ((6,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart9Item3 : decide (((6,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock6RowsPart9 : case5RowsForBlock6Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part9, List.all_cons, List.all_nil, case5SourceBlock6RowsPart9Item0, case5SourceBlock6RowsPart9Item1, case5SourceBlock6RowsPart9Item2, case5SourceBlock6RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart9 :
    case5RowsForBlock6Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart9Item0 (case5BoolAndTrue case5SourceBlock6KeysPart9Item1 (case5BoolAndTrue case5SourceBlock6KeysPart9Item2 (case5BoolAndTrue case5SourceBlock6KeysPart9Item3 rfl))))

private theorem case5SourceBlock6RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry134.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry135.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry152.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry153.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry123.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry124.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry136.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry137.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart10Item0 : case5RowOk ((6,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart10Item0 : decide (((6,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134 (by decide))

theorem case5SourceBlock6RowsPart10Item1 : case5RowOk ((6,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart10Item1 : decide (((6,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135 (by decide))

theorem case5SourceBlock6RowsPart10Item2 : case5RowOk ((6,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry152 case5BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart10Item2 : decide (((6,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry152 case5BEntryMem152 (by decide))

theorem case5SourceBlock6RowsPart10Item3 : case5RowOk ((6,⟨1,1,1,2,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry153 case5BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart10Item3 : decide (((6,⟨1,1,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry153 case5BEntryMem153 (by decide))

theorem case5SourceBlock6RowsPart10 : case5RowsForBlock6Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part10, List.all_cons, List.all_nil, case5SourceBlock6RowsPart10Item0, case5SourceBlock6RowsPart10Item1, case5SourceBlock6RowsPart10Item2, case5SourceBlock6RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart10 :
    case5RowsForBlock6Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart10Item0 (case5BoolAndTrue case5SourceBlock6KeysPart10Item1 (case5BoolAndTrue case5SourceBlock6KeysPart10Item2 (case5BoolAndTrue case5SourceBlock6KeysPart10Item3 rfl))))

theorem case5SourceBlock6RowsPart11Item0 : case5RowOk ((6,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart11Item0 : decide (((6,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock6RowsPart11Item1 : case5RowOk ((6,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart11Item1 : decide (((6,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock6RowsPart11Item2 : case5RowOk ((6,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart11Item2 : decide (((6,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136 (by decide))

theorem case5SourceBlock6RowsPart11Item3 : case5RowOk ((6,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart11Item3 : decide (((6,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137 (by decide))

theorem case5SourceBlock6RowsPart11 : case5RowsForBlock6Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part11, List.all_cons, List.all_nil, case5SourceBlock6RowsPart11Item0, case5SourceBlock6RowsPart11Item1, case5SourceBlock6RowsPart11Item2, case5SourceBlock6RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart11 :
    case5RowsForBlock6Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart11Item0 (case5BoolAndTrue case5SourceBlock6KeysPart11Item1 (case5BoolAndTrue case5SourceBlock6KeysPart11Item2 (case5BoolAndTrue case5SourceBlock6KeysPart11Item3 rfl))))

private theorem case5SourceBlock6RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry154.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry155.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry138.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry139.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry156.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry157.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry158.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry159.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart12Item0 : case5RowOk ((6,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry154 case5BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart12Item0 : decide (((6,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry154 case5BEntryMem154 (by decide))

theorem case5SourceBlock6RowsPart12Item1 : case5RowOk ((6,⟨1,1,1,2,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry155 case5BEntryMem155
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart12Item1 : decide (((6,⟨1,1,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry155 case5BEntryMem155 (by decide))

theorem case5SourceBlock6RowsPart12Item2 : case5RowOk ((6,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart12Item2 : decide (((6,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138 (by decide))

theorem case5SourceBlock6RowsPart12Item3 : case5RowOk ((6,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart12Item3 : decide (((6,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139 (by decide))

theorem case5SourceBlock6RowsPart12 : case5RowsForBlock6Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part12, List.all_cons, List.all_nil, case5SourceBlock6RowsPart12Item0, case5SourceBlock6RowsPart12Item1, case5SourceBlock6RowsPart12Item2, case5SourceBlock6RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart12 :
    case5RowsForBlock6Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart12Item0 (case5BoolAndTrue case5SourceBlock6KeysPart12Item1 (case5BoolAndTrue case5SourceBlock6KeysPart12Item2 (case5BoolAndTrue case5SourceBlock6KeysPart12Item3 rfl))))

theorem case5SourceBlock6RowsPart13Item0 : case5RowOk ((6,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry156 case5BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart13Item0 : decide (((6,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry156 case5BEntryMem156 (by decide))

theorem case5SourceBlock6RowsPart13Item1 : case5RowOk ((6,⟨1,1,1,2,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry157 case5BEntryMem157
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart13Item1 : decide (((6,⟨1,1,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry157 case5BEntryMem157 (by decide))

theorem case5SourceBlock6RowsPart13Item2 : case5RowOk ((6,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry158 case5BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart13Item2 : decide (((6,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry158 case5BEntryMem158 (by decide))

theorem case5SourceBlock6RowsPart13Item3 : case5RowOk ((6,⟨1,1,1,2,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry159 case5BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart13Item3 : decide (((6,⟨1,1,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry159 case5BEntryMem159 (by decide))

theorem case5SourceBlock6RowsPart13 : case5RowsForBlock6Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part13, List.all_cons, List.all_nil, case5SourceBlock6RowsPart13Item0, case5SourceBlock6RowsPart13Item1, case5SourceBlock6RowsPart13Item2, case5SourceBlock6RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart13 :
    case5RowsForBlock6Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart13Item0 (case5BoolAndTrue case5SourceBlock6KeysPart13Item1 (case5BoolAndTrue case5SourceBlock6KeysPart13Item2 (case5BoolAndTrue case5SourceBlock6KeysPart13Item3 rfl))))

private theorem case5SourceBlock6RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry140.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry141.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry160.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry161.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry162.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry163.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry164.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry165.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart14Item0 : case5RowOk ((6,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart14Item0 : decide (((6,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock6RowsPart14Item1 : case5RowOk ((6,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart14Item1 : decide (((6,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141 (by decide))

theorem case5SourceBlock6RowsPart14Item2 : case5RowOk ((6,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart14Item2 : decide (((6,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160 (by decide))

theorem case5SourceBlock6RowsPart14Item3 : case5RowOk ((6,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry161 case5BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart14Item3 : decide (((6,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry161 case5BEntryMem161 (by decide))

theorem case5SourceBlock6RowsPart14 : case5RowsForBlock6Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part14, List.all_cons, List.all_nil, case5SourceBlock6RowsPart14Item0, case5SourceBlock6RowsPart14Item1, case5SourceBlock6RowsPart14Item2, case5SourceBlock6RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart14 :
    case5RowsForBlock6Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart14Item0 (case5BoolAndTrue case5SourceBlock6KeysPart14Item1 (case5BoolAndTrue case5SourceBlock6KeysPart14Item2 (case5BoolAndTrue case5SourceBlock6KeysPart14Item3 rfl))))

theorem case5SourceBlock6RowsPart15Item0 : case5RowOk ((6,⟨1,1,1,3,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry162 case5BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart15Item0 : decide (((6,⟨1,1,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry162 case5BEntryMem162 (by decide))

theorem case5SourceBlock6RowsPart15Item1 : case5RowOk ((6,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart15Item1 : decide (((6,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163 (by decide))

theorem case5SourceBlock6RowsPart15Item2 : case5RowOk ((6,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry164 case5BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart15Item2 : decide (((6,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry164 case5BEntryMem164 (by decide))

theorem case5SourceBlock6RowsPart15Item3 : case5RowOk ((6,⟨1,1,1,3,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry165 case5BEntryMem165
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart15Item3 : decide (((6,⟨1,1,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry165 case5BEntryMem165 (by decide))

theorem case5SourceBlock6RowsPart15 : case5RowsForBlock6Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part15, List.all_cons, List.all_nil, case5SourceBlock6RowsPart15Item0, case5SourceBlock6RowsPart15Item1, case5SourceBlock6RowsPart15Item2, case5SourceBlock6RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart15 :
    case5RowsForBlock6Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart15Item0 (case5BoolAndTrue case5SourceBlock6KeysPart15Item1 (case5BoolAndTrue case5SourceBlock6KeysPart15Item2 (case5BoolAndTrue case5SourceBlock6KeysPart15Item3 rfl))))

private theorem case5SourceBlock6RowsPart16Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry166.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry167.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry168.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry97.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry101.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry106.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry114.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry125.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart16Item0 : case5RowOk ((6,⟨1,1,1,3,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry166 case5BEntryMem166
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart16Item0 : decide (((6,⟨1,1,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry166 case5BEntryMem166 (by decide))

theorem case5SourceBlock6RowsPart16Item1 : case5RowOk ((6,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry167 case5BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart16Item1 : decide (((6,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry167 case5BEntryMem167 (by decide))

theorem case5SourceBlock6RowsPart16Item2 : case5RowOk ((6,⟨1,1,1,4,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry168 case5BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart16Item2 : decide (((6,⟨1,1,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry168 case5BEntryMem168 (by decide))

theorem case5SourceBlock6RowsPart16Item3 : case5RowOk ((6,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart16Item3 : decide (((6,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock6RowsPart16 : case5RowsForBlock6Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part16, List.all_cons, List.all_nil, case5SourceBlock6RowsPart16Item0, case5SourceBlock6RowsPart16Item1, case5SourceBlock6RowsPart16Item2, case5SourceBlock6RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart16 :
    case5RowsForBlock6Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart16Item0 (case5BoolAndTrue case5SourceBlock6KeysPart16Item1 (case5BoolAndTrue case5SourceBlock6KeysPart16Item2 (case5BoolAndTrue case5SourceBlock6KeysPart16Item3 rfl))))

theorem case5SourceBlock6RowsPart17Item0 : case5RowOk ((6,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart17Item0 : decide (((6,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock6RowsPart17Item1 : case5RowOk ((6,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart17Item1 : decide (((6,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock6RowsPart17Item2 : case5RowOk ((6,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart17Item2 : decide (((6,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114 (by decide))

theorem case5SourceBlock6RowsPart17Item3 : case5RowOk ((6,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart16Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart17Item3 : decide (((6,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125 (by decide))

theorem case5SourceBlock6RowsPart17 : case5RowsForBlock6Part17.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part17, List.all_cons, List.all_nil, case5SourceBlock6RowsPart17Item0, case5SourceBlock6RowsPart17Item1, case5SourceBlock6RowsPart17Item2, case5SourceBlock6RowsPart17Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart17 :
    case5RowsForBlock6Part17.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart17Item0 (case5BoolAndTrue case5SourceBlock6KeysPart17Item1 (case5BoolAndTrue case5SourceBlock6KeysPart17Item2 (case5BoolAndTrue case5SourceBlock6KeysPart17Item3 rfl))))

private theorem case5SourceBlock6RowsPart18Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry142.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry169.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry107.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry115.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry126.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry143.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry170.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry127.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart18Item0 : case5RowOk ((6,⟨1,1,2,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry142 case5BEntryMem142
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart18Item0 : decide (((6,⟨1,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry142 case5BEntryMem142 (by decide))

theorem case5SourceBlock6RowsPart18Item1 : case5RowOk ((6,⟨1,1,2,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry169 case5BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart18Item1 : decide (((6,⟨1,1,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry169 case5BEntryMem169 (by decide))

theorem case5SourceBlock6RowsPart18Item2 : case5RowOk ((6,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart18Item2 : decide (((6,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock6RowsPart18Item3 : case5RowOk ((6,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart18Item3 : decide (((6,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115 (by decide))

theorem case5SourceBlock6RowsPart18 : case5RowsForBlock6Part18.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part18, List.all_cons, List.all_nil, case5SourceBlock6RowsPart18Item0, case5SourceBlock6RowsPart18Item1, case5SourceBlock6RowsPart18Item2, case5SourceBlock6RowsPart18Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart18 :
    case5RowsForBlock6Part18.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart18Item0 (case5BoolAndTrue case5SourceBlock6KeysPart18Item1 (case5BoolAndTrue case5SourceBlock6KeysPart18Item2 (case5BoolAndTrue case5SourceBlock6KeysPart18Item3 rfl))))

theorem case5SourceBlock6RowsPart19Item0 : case5RowOk ((6,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart19Item0 : decide (((6,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126 (by decide))

theorem case5SourceBlock6RowsPart19Item1 : case5RowOk ((6,⟨1,1,2,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry143 case5BEntryMem143
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart19Item1 : decide (((6,⟨1,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry143 case5BEntryMem143 (by decide))

theorem case5SourceBlock6RowsPart19Item2 : case5RowOk ((6,⟨1,1,2,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry170 case5BEntryMem170
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart19Item2 : decide (((6,⟨1,1,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry170 case5BEntryMem170 (by decide))

theorem case5SourceBlock6RowsPart19Item3 : case5RowOk ((6,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart18Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart19Item3 : decide (((6,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127 (by decide))

theorem case5SourceBlock6RowsPart19 : case5RowsForBlock6Part19.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part19, List.all_cons, List.all_nil, case5SourceBlock6RowsPart19Item0, case5SourceBlock6RowsPart19Item1, case5SourceBlock6RowsPart19Item2, case5SourceBlock6RowsPart19Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart19 :
    case5RowsForBlock6Part19.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart19Item0 (case5BoolAndTrue case5SourceBlock6KeysPart19Item1 (case5BoolAndTrue case5SourceBlock6KeysPart19Item2 (case5BoolAndTrue case5SourceBlock6KeysPart19Item3 rfl))))

private theorem case5SourceBlock6RowsPart20Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry144.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry171.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry172.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry173.2))) && (((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry128.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry145.2)) && ((sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry174.2) && (sparseRow (case5LookupBlock case5BlockCache 6) case5BEntry175.2)))) = true := by decide +kernel

theorem case5SourceBlock6RowsPart20Item0 : case5RowOk ((6,⟨1,1,2,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry144 case5BEntryMem144
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).1).1).1)
theorem case5SourceBlock6KeysPart20Item0 : decide (((6,⟨1,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry144 case5BEntryMem144 (by decide))

theorem case5SourceBlock6RowsPart20Item1 : case5RowOk ((6,⟨1,1,2,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry171 case5BEntryMem171
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).1).1).2)
theorem case5SourceBlock6KeysPart20Item1 : decide (((6,⟨1,1,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry171 case5BEntryMem171 (by decide))

theorem case5SourceBlock6RowsPart20Item2 : case5RowOk ((6,⟨1,1,2,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry172 case5BEntryMem172
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).1).2).1)
theorem case5SourceBlock6KeysPart20Item2 : decide (((6,⟨1,1,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry172 case5BEntryMem172 (by decide))

theorem case5SourceBlock6RowsPart20Item3 : case5RowOk ((6,⟨1,1,2,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry173 case5BEntryMem173
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).1).2).2)
theorem case5SourceBlock6KeysPart20Item3 : decide (((6,⟨1,1,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry173 case5BEntryMem173 (by decide))

theorem case5SourceBlock6RowsPart20 : case5RowsForBlock6Part20.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part20, List.all_cons, List.all_nil, case5SourceBlock6RowsPart20Item0, case5SourceBlock6RowsPart20Item1, case5SourceBlock6RowsPart20Item2, case5SourceBlock6RowsPart20Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart20 :
    case5RowsForBlock6Part20.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart20Item0 (case5BoolAndTrue case5SourceBlock6KeysPart20Item1 (case5BoolAndTrue case5SourceBlock6KeysPart20Item2 (case5BoolAndTrue case5SourceBlock6KeysPart20Item3 rfl))))

theorem case5SourceBlock6RowsPart21Item0 : case5RowOk ((6,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry128 case5BEntryMem128
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).2).1).1)
theorem case5SourceBlock6KeysPart21Item0 : decide (((6,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry128 case5BEntryMem128 (by decide))

theorem case5SourceBlock6RowsPart21Item1 : case5RowOk ((6,⟨1,1,3,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry145 case5BEntryMem145
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).2).1).2)
theorem case5SourceBlock6KeysPart21Item1 : decide (((6,⟨1,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry145 case5BEntryMem145 (by decide))

theorem case5SourceBlock6RowsPart21Item2 : case5RowOk ((6,⟨1,1,3,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry174 case5BEntryMem174
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).2).2).1)
theorem case5SourceBlock6KeysPart21Item2 : decide (((6,⟨1,1,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry174 case5BEntryMem174 (by decide))

theorem case5SourceBlock6RowsPart21Item3 : case5RowOk ((6,⟨1,1,3,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((6,⟨1,1,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry175 case5BEntryMem175
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock6RowsPart20Item0_batch).2).2).2)
theorem case5SourceBlock6KeysPart21Item3 : decide (((6,⟨1,1,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((6,⟨1,1,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry175 case5BEntryMem175 (by decide))

theorem case5SourceBlock6RowsPart21 : case5RowsForBlock6Part21.all case5RowOk = true := by
  simp only [case5RowsForBlock6Part21, List.all_cons, List.all_nil, case5SourceBlock6RowsPart21Item0, case5SourceBlock6RowsPart21Item1, case5SourceBlock6RowsPart21Item2, case5SourceBlock6RowsPart21Item3, Bool.true_and]

theorem case5SourceBlock6KeysPart21 :
    case5RowsForBlock6Part21.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((6,⟨1,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((6,⟨1,1,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock6KeysPart21Item0 (case5BoolAndTrue case5SourceBlock6KeysPart21Item1 (case5BoolAndTrue case5SourceBlock6KeysPart21Item2 (case5BoolAndTrue case5SourceBlock6KeysPart21Item3 rfl))))

theorem case5SourceBlock6Rows :
    case5RangeCheck case5ActualBlockRowsOK 6 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock6.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock6RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock6RowsPart0 p hp

theorem case5SourceBlock6Keys :
    case5RangeCheck case5ActualBlockKeysOK 6 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock6 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock6KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock6KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
