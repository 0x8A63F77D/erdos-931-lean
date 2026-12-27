module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock18Enum :
    case5RangeCheck case5RowBlockCheck 18 1 = true :=
  case5BoundedRows_check 18 (by decide +kernel)

private theorem case5SourceBlock18RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry88.2)) && ((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry90.2))) && (((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry92.2)) && ((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry98.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry102.2)))) = true := by decide +kernel

theorem case5SourceBlock18RowsPart0Item0 : case5RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock18KeysPart0Item0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock18RowsPart0Item1 : case5RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock18KeysPart0Item1 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock18RowsPart0Item2 : case5RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock18KeysPart0Item2 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock18RowsPart0Item3 : case5RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock18KeysPart0Item3 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock18RowsPart0 : case5RowsForBlock18Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock18Part0, List.all_cons, List.all_nil, case5SourceBlock18RowsPart0Item0, case5SourceBlock18RowsPart0Item1, case5SourceBlock18RowsPart0Item2, case5SourceBlock18RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock18KeysPart0 :
    case5RowsForBlock18Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock18KeysPart0Item0 (case5BoolAndTrue case5SourceBlock18KeysPart0Item1 (case5BoolAndTrue case5SourceBlock18KeysPart0Item2 (case5BoolAndTrue case5SourceBlock18KeysPart0Item3 rfl))))

theorem case5SourceBlock18RowsPart1Item0 : case5RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock18KeysPart1Item0 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock18RowsPart1Item1 : case5RowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock18KeysPart1Item1 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock18RowsPart1Item2 : case5RowOk ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock18KeysPart1Item2 : decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock18RowsPart1Item3 : case5RowOk ((18,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock18KeysPart1Item3 : decide (((18,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock18RowsPart1 : case5RowsForBlock18Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock18Part1, List.all_cons, List.all_nil, case5SourceBlock18RowsPart1Item0, case5SourceBlock18RowsPart1Item1, case5SourceBlock18RowsPart1Item2, case5SourceBlock18RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock18KeysPart1 :
    case5RowsForBlock18Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock18KeysPart1Item0 (case5BoolAndTrue case5SourceBlock18KeysPart1Item1 (case5BoolAndTrue case5SourceBlock18KeysPart1Item2 (case5BoolAndTrue case5SourceBlock18KeysPart1Item3 rfl))))

private theorem case5SourceBlock18RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry94.2)) && ((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry99.2))) && (((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry96.2)) && ((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry100.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry104.2)))) = true := by decide +kernel

theorem case5SourceBlock18RowsPart2Item0 : case5RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock18KeysPart2Item0 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock18RowsPart2Item1 : case5RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock18KeysPart2Item1 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock18RowsPart2Item2 : case5RowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock18KeysPart2Item2 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock18RowsPart2Item3 : case5RowOk ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock18KeysPart2Item3 : decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock18RowsPart2 : case5RowsForBlock18Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock18Part2, List.all_cons, List.all_nil, case5SourceBlock18RowsPart2Item0, case5SourceBlock18RowsPart2Item1, case5SourceBlock18RowsPart2Item2, case5SourceBlock18RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock18KeysPart2 :
    case5RowsForBlock18Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock18KeysPart2Item0 (case5BoolAndTrue case5SourceBlock18KeysPart2Item1 (case5BoolAndTrue case5SourceBlock18KeysPart2Item2 (case5BoolAndTrue case5SourceBlock18KeysPart2Item3 rfl))))

theorem case5SourceBlock18RowsPart3Item0 : case5RowOk ((18,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock18KeysPart3Item0 : decide (((18,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock18RowsPart3Item1 : case5RowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock18KeysPart3Item1 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock18RowsPart3Item2 : case5RowOk ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock18KeysPart3Item2 : decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock18RowsPart3Item3 : case5RowOk ((18,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock18KeysPart3Item3 : decide (((18,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock18RowsPart3 : case5RowsForBlock18Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock18Part3, List.all_cons, List.all_nil, case5SourceBlock18RowsPart3Item0, case5SourceBlock18RowsPart3Item1, case5SourceBlock18RowsPart3Item2, case5SourceBlock18RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock18KeysPart3 :
    case5RowsForBlock18Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock18KeysPart3Item0 (case5BoolAndTrue case5SourceBlock18KeysPart3Item1 (case5BoolAndTrue case5SourceBlock18KeysPart3Item2 (case5BoolAndTrue case5SourceBlock18KeysPart3Item3 rfl))))

private theorem case5SourceBlock18RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry112.2)) && ((sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry113.2) && (sparseRow (case5LookupBlock case5BlockCache 18) case5BEntry97.2))) = true := by decide +kernel

theorem case5SourceBlock18RowsPart4Item0 : case5RowOk ((18,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart4Item0_batch).1).1)
theorem case5SourceBlock18KeysPart4Item0 : decide (((18,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock18RowsPart4Item1 : case5RowOk ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart4Item0_batch).1).2)
theorem case5SourceBlock18KeysPart4Item1 : decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock18RowsPart4Item2 : case5RowOk ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart4Item0_batch).2).1)
theorem case5SourceBlock18KeysPart4Item2 : decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock18RowsPart4Item3 : case5RowOk ((18,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((18,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock18RowsPart4Item0_batch).2).2)
theorem case5SourceBlock18KeysPart4Item3 : decide (((18,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((18,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock18RowsPart4 : case5RowsForBlock18Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock18Part4, List.all_cons, List.all_nil, case5SourceBlock18RowsPart4Item0, case5SourceBlock18RowsPart4Item1, case5SourceBlock18RowsPart4Item2, case5SourceBlock18RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock18KeysPart4 :
    case5RowsForBlock18Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((18,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((18,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock18KeysPart4Item0 (case5BoolAndTrue case5SourceBlock18KeysPart4Item1 (case5BoolAndTrue case5SourceBlock18KeysPart4Item2 (case5BoolAndTrue case5SourceBlock18KeysPart4Item3 rfl))))

theorem case5SourceBlock18Rows :
    case5RangeCheck case5ActualBlockRowsOK 18 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock18.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock18RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock18RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock18RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock18RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock18RowsPart0 p hp

theorem case5SourceBlock18Keys :
    case5RangeCheck case5ActualBlockKeysOK 18 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock18.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock18 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock18KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock18KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock18KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock18KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock18KeysPart0 p hp


theorem case5SourceBlock19Enum :
    case5RangeCheck case5RowBlockCheck 19 1 = true :=
  case5BoundedRows_check 19 (by decide +kernel)

private theorem case5SourceBlock19RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock19RowsPart0Item0 : case5RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock19KeysPart0Item0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock19RowsPart0Item1 : case5RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock19KeysPart0Item1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock19RowsPart0Item2 : case5RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock19KeysPart0Item2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock19RowsPart0Item3 : case5RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock19KeysPart0Item3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock19RowsPart0 : case5RowsForBlock19Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part0, List.all_cons, List.all_nil, case5SourceBlock19RowsPart0Item0, case5SourceBlock19RowsPart0Item1, case5SourceBlock19RowsPart0Item2, case5SourceBlock19RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart0 :
    case5RowsForBlock19Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart0Item0 (case5BoolAndTrue case5SourceBlock19KeysPart0Item1 (case5BoolAndTrue case5SourceBlock19KeysPart0Item2 (case5BoolAndTrue case5SourceBlock19KeysPart0Item3 rfl))))

theorem case5SourceBlock19RowsPart1Item0 : case5RowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock19KeysPart1Item0 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock19RowsPart1Item1 : case5RowOk ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock19KeysPart1Item1 : decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock19RowsPart1Item2 : case5RowOk ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock19KeysPart1Item2 : decide (((19,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock19RowsPart1Item3 : case5RowOk ((19,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock19KeysPart1Item3 : decide (((19,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock19RowsPart1 : case5RowsForBlock19Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part1, List.all_cons, List.all_nil, case5SourceBlock19RowsPart1Item0, case5SourceBlock19RowsPart1Item1, case5SourceBlock19RowsPart1Item2, case5SourceBlock19RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart1 :
    case5RowsForBlock19Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart1Item0 (case5BoolAndTrue case5SourceBlock19KeysPart1Item1 (case5BoolAndTrue case5SourceBlock19KeysPart1Item2 (case5BoolAndTrue case5SourceBlock19KeysPart1Item3 rfl))))

private theorem case5SourceBlock19RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry94.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry99.2))) && (((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry109.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry100.2)))) = true := by decide +kernel

theorem case5SourceBlock19RowsPart2Item0 : case5RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock19KeysPart2Item0 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock19RowsPart2Item1 : case5RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock19KeysPart2Item1 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock19RowsPart2Item2 : case5RowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock19KeysPart2Item2 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock19RowsPart2Item3 : case5RowOk ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock19KeysPart2Item3 : decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock19RowsPart2 : case5RowsForBlock19Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part2, List.all_cons, List.all_nil, case5SourceBlock19RowsPart2Item0, case5SourceBlock19RowsPart2Item1, case5SourceBlock19RowsPart2Item2, case5SourceBlock19RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart2 :
    case5RowsForBlock19Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart2Item0 (case5BoolAndTrue case5SourceBlock19KeysPart2Item1 (case5BoolAndTrue case5SourceBlock19KeysPart2Item2 (case5BoolAndTrue case5SourceBlock19KeysPart2Item3 rfl))))

theorem case5SourceBlock19RowsPart3Item0 : case5RowOk ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock19KeysPart3Item0 : decide (((19,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock19RowsPart3Item1 : case5RowOk ((19,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock19KeysPart3Item1 : decide (((19,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock19RowsPart3Item2 : case5RowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock19KeysPart3Item2 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock19RowsPart3Item3 : case5RowOk ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock19KeysPart3Item3 : decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock19RowsPart3 : case5RowsForBlock19Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part3, List.all_cons, List.all_nil, case5SourceBlock19RowsPart3Item0, case5SourceBlock19RowsPart3Item1, case5SourceBlock19RowsPart3Item2, case5SourceBlock19RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart3 :
    case5RowsForBlock19Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart3Item0 (case5BoolAndTrue case5SourceBlock19KeysPart3Item1 (case5BoolAndTrue case5SourceBlock19KeysPart3Item2 (case5BoolAndTrue case5SourceBlock19KeysPart3Item3 rfl))))

private theorem case5SourceBlock19RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry110.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry111.2))) && (((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry113.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry122.2)))) = true := by decide +kernel

theorem case5SourceBlock19RowsPart4Item0 : case5RowOk ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock19KeysPart4Item0 : decide (((19,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock19RowsPart4Item1 : case5RowOk ((19,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock19KeysPart4Item1 : decide (((19,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock19RowsPart4Item2 : case5RowOk ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock19KeysPart4Item2 : decide (((19,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock19RowsPart4Item3 : case5RowOk ((19,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock19KeysPart4Item3 : decide (((19,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock19RowsPart4 : case5RowsForBlock19Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part4, List.all_cons, List.all_nil, case5SourceBlock19RowsPart4Item0, case5SourceBlock19RowsPart4Item1, case5SourceBlock19RowsPart4Item2, case5SourceBlock19RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart4 :
    case5RowsForBlock19Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart4Item0 (case5BoolAndTrue case5SourceBlock19KeysPart4Item1 (case5BoolAndTrue case5SourceBlock19KeysPart4Item2 (case5BoolAndTrue case5SourceBlock19KeysPart4Item3 rfl))))

theorem case5SourceBlock19RowsPart5Item0 : case5RowOk ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock19KeysPart5Item0 : decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock19RowsPart5Item1 : case5RowOk ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock19KeysPart5Item1 : decide (((19,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock19RowsPart5Item2 : case5RowOk ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock19KeysPart5Item2 : decide (((19,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock19RowsPart5Item3 : case5RowOk ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock19KeysPart5Item3 : decide (((19,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock19RowsPart5 : case5RowsForBlock19Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part5, List.all_cons, List.all_nil, case5SourceBlock19RowsPart5Item0, case5SourceBlock19RowsPart5Item1, case5SourceBlock19RowsPart5Item2, case5SourceBlock19RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart5 :
    case5RowsForBlock19Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart5Item0 (case5BoolAndTrue case5SourceBlock19KeysPart5Item1 (case5BoolAndTrue case5SourceBlock19KeysPart5Item2 (case5BoolAndTrue case5SourceBlock19KeysPart5Item3 rfl))))

private theorem case5SourceBlock19RowsPart6Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry123.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry124.2)) && ((sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry97.2) && (sparseRow (case5LookupBlock case5BlockCache 19) case5BEntry101.2))) = true := by decide +kernel

theorem case5SourceBlock19RowsPart6Item0 : case5RowOk ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart6Item0_batch).1).1)
theorem case5SourceBlock19KeysPart6Item0 : decide (((19,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock19RowsPart6Item1 : case5RowOk ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart6Item0_batch).1).2)
theorem case5SourceBlock19KeysPart6Item1 : decide (((19,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock19RowsPart6Item2 : case5RowOk ((19,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart6Item0_batch).2).1)
theorem case5SourceBlock19KeysPart6Item2 : decide (((19,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock19RowsPart6Item3 : case5RowOk ((19,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((19,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock19RowsPart6Item0_batch).2).2)
theorem case5SourceBlock19KeysPart6Item3 : decide (((19,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((19,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock19RowsPart6 : case5RowsForBlock19Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock19Part6, List.all_cons, List.all_nil, case5SourceBlock19RowsPart6Item0, case5SourceBlock19RowsPart6Item1, case5SourceBlock19RowsPart6Item2, case5SourceBlock19RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock19KeysPart6 :
    case5RowsForBlock19Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((19,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((19,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock19KeysPart6Item0 (case5BoolAndTrue case5SourceBlock19KeysPart6Item1 (case5BoolAndTrue case5SourceBlock19KeysPart6Item2 (case5BoolAndTrue case5SourceBlock19KeysPart6Item3 rfl))))

theorem case5SourceBlock19Rows :
    case5RangeCheck case5ActualBlockRowsOK 19 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock19.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock19RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock19RowsPart0 p hp

theorem case5SourceBlock19Keys :
    case5RangeCheck case5ActualBlockKeysOK 19 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock19.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock19 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock19KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock19KeysPart0 p hp


theorem case5SourceBlock20Enum :
    case5RangeCheck case5RowBlockCheck 20 1 = true :=
  case5BoundedRows_check 20 (by decide +kernel)

private theorem case5SourceBlock20RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart0Item0 : case5RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock20KeysPart0Item0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock20RowsPart0Item1 : case5RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock20KeysPart0Item1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock20RowsPart0Item2 : case5RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock20KeysPart0Item2 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock20RowsPart0Item3 : case5RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock20KeysPart0Item3 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock20RowsPart0 : case5RowsForBlock20Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part0, List.all_cons, List.all_nil, case5SourceBlock20RowsPart0Item0, case5SourceBlock20RowsPart0Item1, case5SourceBlock20RowsPart0Item2, case5SourceBlock20RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart0 :
    case5RowsForBlock20Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart0Item0 (case5BoolAndTrue case5SourceBlock20KeysPart0Item1 (case5BoolAndTrue case5SourceBlock20KeysPart0Item2 (case5BoolAndTrue case5SourceBlock20KeysPart0Item3 rfl))))

theorem case5SourceBlock20RowsPart1Item0 : case5RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock20KeysPart1Item0 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock20RowsPart1Item1 : case5RowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock20KeysPart1Item1 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock20RowsPart1Item2 : case5RowOk ((20,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart1Item2 : decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock20RowsPart1Item3 : case5RowOk ((20,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart1Item3 : decide (((20,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock20RowsPart1 : case5RowsForBlock20Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part1, List.all_cons, List.all_nil, case5SourceBlock20RowsPart1Item0, case5SourceBlock20RowsPart1Item1, case5SourceBlock20RowsPart1Item2, case5SourceBlock20RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart1 :
    case5RowsForBlock20Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart1Item0 (case5BoolAndTrue case5SourceBlock20KeysPart1Item1 (case5BoolAndTrue case5SourceBlock20KeysPart1Item2 (case5BoolAndTrue case5SourceBlock20KeysPart1Item3 rfl))))

private theorem case5SourceBlock20RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry116.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry95.2))) && (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry103.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry109.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry117.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart2Item0 : case5RowOk ((20,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock20KeysPart2Item0 : decide (((20,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116 (by decide))

theorem case5SourceBlock20RowsPart2Item1 : case5RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock20KeysPart2Item1 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock20RowsPart2Item2 : case5RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock20KeysPart2Item2 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock20RowsPart2Item3 : case5RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock20KeysPart2Item3 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock20RowsPart2 : case5RowsForBlock20Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part2, List.all_cons, List.all_nil, case5SourceBlock20RowsPart2Item0, case5SourceBlock20RowsPart2Item1, case5SourceBlock20RowsPart2Item2, case5SourceBlock20RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart2 :
    case5RowsForBlock20Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart2Item0 (case5BoolAndTrue case5SourceBlock20KeysPart2Item1 (case5BoolAndTrue case5SourceBlock20KeysPart2Item2 (case5BoolAndTrue case5SourceBlock20KeysPart2Item3 rfl))))

theorem case5SourceBlock20RowsPart3Item0 : case5RowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock20KeysPart3Item0 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock20RowsPart3Item1 : case5RowOk ((20,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock20KeysPart3Item1 : decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock20RowsPart3Item2 : case5RowOk ((20,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart3Item2 : decide (((20,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock20RowsPart3Item3 : case5RowOk ((20,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart3Item3 : decide (((20,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117 (by decide))

theorem case5SourceBlock20RowsPart3 : case5RowsForBlock20Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part3, List.all_cons, List.all_nil, case5SourceBlock20RowsPart3Item0, case5SourceBlock20RowsPart3Item1, case5SourceBlock20RowsPart3Item2, case5SourceBlock20RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart3 :
    case5RowsForBlock20Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart3Item0 (case5BoolAndTrue case5SourceBlock20KeysPart3Item1 (case5BoolAndTrue case5SourceBlock20KeysPart3Item2 (case5BoolAndTrue case5SourceBlock20KeysPart3Item3 rfl))))

private theorem case5SourceBlock20RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry110.2))) && (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry118.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry105.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry111.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry119.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart4Item0 : case5RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock20KeysPart4Item0 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock20RowsPart4Item1 : case5RowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock20KeysPart4Item1 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock20RowsPart4Item2 : case5RowOk ((20,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock20KeysPart4Item2 : decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock20RowsPart4Item3 : case5RowOk ((20,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock20KeysPart4Item3 : decide (((20,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock20RowsPart4 : case5RowsForBlock20Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part4, List.all_cons, List.all_nil, case5SourceBlock20RowsPart4Item0, case5SourceBlock20RowsPart4Item1, case5SourceBlock20RowsPart4Item2, case5SourceBlock20RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart4 :
    case5RowsForBlock20Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart4Item0 (case5BoolAndTrue case5SourceBlock20KeysPart4Item1 (case5BoolAndTrue case5SourceBlock20KeysPart4Item2 (case5BoolAndTrue case5SourceBlock20KeysPart4Item3 rfl))))

theorem case5SourceBlock20RowsPart5Item0 : case5RowOk ((20,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock20KeysPart5Item0 : decide (((20,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118 (by decide))

theorem case5SourceBlock20RowsPart5Item1 : case5RowOk ((20,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock20KeysPart5Item1 : decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock20RowsPart5Item2 : case5RowOk ((20,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart5Item2 : decide (((20,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock20RowsPart5Item3 : case5RowOk ((20,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart5Item3 : decide (((20,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119 (by decide))

theorem case5SourceBlock20RowsPart5 : case5RowsForBlock20Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part5, List.all_cons, List.all_nil, case5SourceBlock20RowsPart5Item0, case5SourceBlock20RowsPart5Item1, case5SourceBlock20RowsPart5Item2, case5SourceBlock20RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart5 :
    case5RowsForBlock20Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart5Item0 (case5BoolAndTrue case5SourceBlock20KeysPart5Item1 (case5BoolAndTrue case5SourceBlock20KeysPart5Item2 (case5BoolAndTrue case5SourceBlock20KeysPart5Item3 rfl))))

private theorem case5SourceBlock20RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry120.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry112.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry113.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry121.2))) && (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry122.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry134.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry135.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry123.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart6Item0 : case5RowOk ((20,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock20KeysPart6Item0 : decide (((20,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120 (by decide))

theorem case5SourceBlock20RowsPart6Item1 : case5RowOk ((20,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock20KeysPart6Item1 : decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock20RowsPart6Item2 : case5RowOk ((20,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock20KeysPart6Item2 : decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock20RowsPart6Item3 : case5RowOk ((20,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock20KeysPart6Item3 : decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock20RowsPart6 : case5RowsForBlock20Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part6, List.all_cons, List.all_nil, case5SourceBlock20RowsPart6Item0, case5SourceBlock20RowsPart6Item1, case5SourceBlock20RowsPart6Item2, case5SourceBlock20RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart6 :
    case5RowsForBlock20Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart6Item0 (case5BoolAndTrue case5SourceBlock20KeysPart6Item1 (case5BoolAndTrue case5SourceBlock20KeysPart6Item2 (case5BoolAndTrue case5SourceBlock20KeysPart6Item3 rfl))))

theorem case5SourceBlock20RowsPart7Item0 : case5RowOk ((20,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock20KeysPart7Item0 : decide (((20,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock20RowsPart7Item1 : case5RowOk ((20,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock20KeysPart7Item1 : decide (((20,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134 (by decide))

theorem case5SourceBlock20RowsPart7Item2 : case5RowOk ((20,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart7Item2 : decide (((20,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135 (by decide))

theorem case5SourceBlock20RowsPart7Item3 : case5RowOk ((20,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart7Item3 : decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock20RowsPart7 : case5RowsForBlock20Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part7, List.all_cons, List.all_nil, case5SourceBlock20RowsPart7Item0, case5SourceBlock20RowsPart7Item1, case5SourceBlock20RowsPart7Item2, case5SourceBlock20RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart7 :
    case5RowsForBlock20Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart7Item0 (case5BoolAndTrue case5SourceBlock20KeysPart7Item1 (case5BoolAndTrue case5SourceBlock20KeysPart7Item2 (case5BoolAndTrue case5SourceBlock20KeysPart7Item3 rfl))))

private theorem case5SourceBlock20RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry124.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry136.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry137.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry138.2))) && (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry139.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry140.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry141.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry160.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart8Item0 : case5RowOk ((20,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock20KeysPart8Item0 : decide (((20,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock20RowsPart8Item1 : case5RowOk ((20,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock20KeysPart8Item1 : decide (((20,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136 (by decide))

theorem case5SourceBlock20RowsPart8Item2 : case5RowOk ((20,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock20KeysPart8Item2 : decide (((20,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137 (by decide))

theorem case5SourceBlock20RowsPart8Item3 : case5RowOk ((20,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock20KeysPart8Item3 : decide (((20,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138 (by decide))

theorem case5SourceBlock20RowsPart8 : case5RowsForBlock20Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part8, List.all_cons, List.all_nil, case5SourceBlock20RowsPart8Item0, case5SourceBlock20RowsPart8Item1, case5SourceBlock20RowsPart8Item2, case5SourceBlock20RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart8 :
    case5RowsForBlock20Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart8Item0 (case5BoolAndTrue case5SourceBlock20KeysPart8Item1 (case5BoolAndTrue case5SourceBlock20KeysPart8Item2 (case5BoolAndTrue case5SourceBlock20KeysPart8Item3 rfl))))

theorem case5SourceBlock20RowsPart9Item0 : case5RowOk ((20,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock20KeysPart9Item0 : decide (((20,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139 (by decide))

theorem case5SourceBlock20RowsPart9Item1 : case5RowOk ((20,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock20KeysPart9Item1 : decide (((20,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock20RowsPart9Item2 : case5RowOk ((20,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart9Item2 : decide (((20,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141 (by decide))

theorem case5SourceBlock20RowsPart9Item3 : case5RowOk ((20,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart9Item3 : decide (((20,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160 (by decide))

theorem case5SourceBlock20RowsPart9 : case5RowsForBlock20Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part9, List.all_cons, List.all_nil, case5SourceBlock20RowsPart9Item0, case5SourceBlock20RowsPart9Item1, case5SourceBlock20RowsPart9Item2, case5SourceBlock20RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart9 :
    case5RowsForBlock20Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart9Item0 (case5BoolAndTrue case5SourceBlock20KeysPart9Item1 (case5BoolAndTrue case5SourceBlock20KeysPart9Item2 (case5BoolAndTrue case5SourceBlock20KeysPart9Item3 rfl))))

private theorem case5SourceBlock20RowsPart10Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry163.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry97.2)) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry101.2) && ((sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry106.2) && (sparseRow (case5LookupBlock case5BlockCache 20) case5BEntry107.2)))) = true := by decide +kernel

theorem case5SourceBlock20RowsPart10Item0 : case5RowOk ((20,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart10Item0_batch).1).1)
theorem case5SourceBlock20KeysPart10Item0 : decide (((20,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163 (by decide))

theorem case5SourceBlock20RowsPart10Item1 : case5RowOk ((20,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart10Item0_batch).1).2)
theorem case5SourceBlock20KeysPart10Item1 : decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock20RowsPart10Item2 : case5RowOk ((20,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart10Item0_batch).2).1)
theorem case5SourceBlock20KeysPart10Item2 : decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock20RowsPart10Item3 : case5RowOk ((20,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock20KeysPart10Item3 : decide (((20,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock20RowsPart10 : case5RowsForBlock20Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part10, List.all_cons, List.all_nil, case5SourceBlock20RowsPart10Item0, case5SourceBlock20RowsPart10Item1, case5SourceBlock20RowsPart10Item2, case5SourceBlock20RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock20KeysPart10 :
    case5RowsForBlock20Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((20,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart10Item0 (case5BoolAndTrue case5SourceBlock20KeysPart10Item1 (case5BoolAndTrue case5SourceBlock20KeysPart10Item2 (case5BoolAndTrue case5SourceBlock20KeysPart10Item3 rfl))))

theorem case5SourceBlock20RowsPart11Item0 : case5RowOk ((20,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((20,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock20RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock20KeysPart11Item0 : decide (((20,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((20,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock20RowsPart11 : case5RowsForBlock20Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock20Part11, List.all_cons, List.all_nil, case5SourceBlock20RowsPart11Item0, Bool.true_and]

theorem case5SourceBlock20KeysPart11 :
    case5RowsForBlock20Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((20,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock20KeysPart11Item0 rfl)

theorem case5SourceBlock20Rows :
    case5RangeCheck case5ActualBlockRowsOK 20 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock20.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock20RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock20RowsPart0 p hp

theorem case5SourceBlock20Keys :
    case5RangeCheck case5ActualBlockKeysOK 20 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock20.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock20 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock20KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock20KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
