module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock34Enum :
    case5RangeCheck case5RowBlockCheck 34 1 = true :=
  case5BoundedRows_check 34 (by decide +kernel)

private theorem case5SourceBlock34RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock34RowsPart0Item0 : case5RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock34KeysPart0Item0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock34RowsPart0Item1 : case5RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock34KeysPart0Item1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock34RowsPart0Item2 : case5RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock34KeysPart0Item2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock34RowsPart0Item3 : case5RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock34KeysPart0Item3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock34RowsPart0 : case5RowsForBlock34Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part0, List.all_cons, List.all_nil, case5SourceBlock34RowsPart0Item0, case5SourceBlock34RowsPart0Item1, case5SourceBlock34RowsPart0Item2, case5SourceBlock34RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock34KeysPart0 :
    case5RowsForBlock34Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart0Item0 (case5BoolAndTrue case5SourceBlock34KeysPart0Item1 (case5BoolAndTrue case5SourceBlock34KeysPart0Item2 (case5BoolAndTrue case5SourceBlock34KeysPart0Item3 rfl))))

theorem case5SourceBlock34RowsPart1Item0 : case5RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock34KeysPart1Item0 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock34RowsPart1Item1 : case5RowOk ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock34KeysPart1Item1 : decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock34RowsPart1Item2 : case5RowOk ((34,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock34KeysPart1Item2 : decide (((34,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock34RowsPart1Item3 : case5RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock34KeysPart1Item3 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock34RowsPart1 : case5RowsForBlock34Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part1, List.all_cons, List.all_nil, case5SourceBlock34RowsPart1Item0, case5SourceBlock34RowsPart1Item1, case5SourceBlock34RowsPart1Item2, case5SourceBlock34RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock34KeysPart1 :
    case5RowsForBlock34Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart1Item0 (case5BoolAndTrue case5SourceBlock34KeysPart1Item1 (case5BoolAndTrue case5SourceBlock34KeysPart1Item2 (case5BoolAndTrue case5SourceBlock34KeysPart1Item3 rfl))))

private theorem case5SourceBlock34RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry95.2)) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry103.2))) && (((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry105.2)))) = true := by decide +kernel

theorem case5SourceBlock34RowsPart2Item0 : case5RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock34KeysPart2Item0 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock34RowsPart2Item1 : case5RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock34KeysPart2Item1 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock34RowsPart2Item2 : case5RowOk ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock34KeysPart2Item2 : decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock34RowsPart2Item3 : case5RowOk ((34,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock34KeysPart2Item3 : decide (((34,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock34RowsPart2 : case5RowsForBlock34Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part2, List.all_cons, List.all_nil, case5SourceBlock34RowsPart2Item0, case5SourceBlock34RowsPart2Item1, case5SourceBlock34RowsPart2Item2, case5SourceBlock34RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock34KeysPart2 :
    case5RowsForBlock34Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart2Item0 (case5BoolAndTrue case5SourceBlock34KeysPart2Item1 (case5BoolAndTrue case5SourceBlock34KeysPart2Item2 (case5BoolAndTrue case5SourceBlock34KeysPart2Item3 rfl))))

theorem case5SourceBlock34RowsPart3Item0 : case5RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock34KeysPart3Item0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock34RowsPart3Item1 : case5RowOk ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock34KeysPart3Item1 : decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock34RowsPart3Item2 : case5RowOk ((34,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock34KeysPart3Item2 : decide (((34,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock34RowsPart3Item3 : case5RowOk ((34,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock34KeysPart3Item3 : decide (((34,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock34RowsPart3 : case5RowsForBlock34Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part3, List.all_cons, List.all_nil, case5SourceBlock34RowsPart3Item0, case5SourceBlock34RowsPart3Item1, case5SourceBlock34RowsPart3Item2, case5SourceBlock34RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock34KeysPart3 :
    case5RowsForBlock34Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart3Item0 (case5BoolAndTrue case5SourceBlock34KeysPart3Item1 (case5BoolAndTrue case5SourceBlock34KeysPart3Item2 (case5BoolAndTrue case5SourceBlock34KeysPart3Item3 rfl))))

private theorem case5SourceBlock34RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry112.2) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry113.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry121.2))) && (((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry122.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry123.2)) && ((sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry124.2) && (sparseRow (case5LookupBlock case5BlockCache 34) case5BEntry140.2)))) = true := by decide +kernel

theorem case5SourceBlock34RowsPart4Item0 : case5RowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).1).1)
theorem case5SourceBlock34KeysPart4Item0 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock34RowsPart4Item1 : case5RowOk ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock34KeysPart4Item1 : decide (((34,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock34RowsPart4Item2 : case5RowOk ((34,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock34KeysPart4Item2 : decide (((34,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock34RowsPart4Item3 : case5RowOk ((34,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock34KeysPart4Item3 : decide (((34,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock34RowsPart4 : case5RowsForBlock34Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part4, List.all_cons, List.all_nil, case5SourceBlock34RowsPart4Item0, case5SourceBlock34RowsPart4Item1, case5SourceBlock34RowsPart4Item2, case5SourceBlock34RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock34KeysPart4 :
    case5RowsForBlock34Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart4Item0 (case5BoolAndTrue case5SourceBlock34KeysPart4Item1 (case5BoolAndTrue case5SourceBlock34KeysPart4Item2 (case5BoolAndTrue case5SourceBlock34KeysPart4Item3 rfl))))

theorem case5SourceBlock34RowsPart5Item0 : case5RowOk ((34,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock34KeysPart5Item0 : decide (((34,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock34RowsPart5Item1 : case5RowOk ((34,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock34KeysPart5Item1 : decide (((34,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock34RowsPart5Item2 : case5RowOk ((34,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((34,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock34RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock34KeysPart5Item2 : decide (((34,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((34,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock34RowsPart5 : case5RowsForBlock34Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock34Part5, List.all_cons, List.all_nil, case5SourceBlock34RowsPart5Item0, case5SourceBlock34RowsPart5Item1, case5SourceBlock34RowsPart5Item2, Bool.true_and]

theorem case5SourceBlock34KeysPart5 :
    case5RowsForBlock34Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((34,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock34KeysPart5Item0 (case5BoolAndTrue case5SourceBlock34KeysPart5Item1 (case5BoolAndTrue case5SourceBlock34KeysPart5Item2 rfl)))

theorem case5SourceBlock34Rows :
    case5RangeCheck case5ActualBlockRowsOK 34 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock34.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock34RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock34RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock34RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock34RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock34RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock34RowsPart0 p hp

theorem case5SourceBlock34Keys :
    case5RangeCheck case5ActualBlockKeysOK 34 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock34.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock34KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock34KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock34KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock34KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock34KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock34KeysPart0 p hp


theorem case5SourceBlock35Enum :
    case5RangeCheck case5RowBlockCheck 35 1 = true :=
  case5BoundedRows_check 35 (by decide +kernel)

private theorem case5SourceBlock35RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry11.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry12.2)))) = true := by decide +kernel

theorem case5SourceBlock35RowsPart0Item0 : case5RowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock35KeysPart0Item0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock35RowsPart0Item1 : case5RowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock35KeysPart0Item1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock35RowsPart0Item2 : case5RowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock35KeysPart0Item2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock35RowsPart0Item3 : case5RowOk ((35,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock35KeysPart0Item3 : decide (((35,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock35RowsPart0 : case5RowsForBlock35Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock35Part0, List.all_cons, List.all_nil, case5SourceBlock35RowsPart0Item0, case5SourceBlock35RowsPart0Item1, case5SourceBlock35RowsPart0Item2, case5SourceBlock35RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock35KeysPart0 :
    case5RowsForBlock35Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock35KeysPart0Item0 (case5BoolAndTrue case5SourceBlock35KeysPart0Item1 (case5BoolAndTrue case5SourceBlock35KeysPart0Item2 (case5BoolAndTrue case5SourceBlock35KeysPart0Item3 rfl))))

theorem case5SourceBlock35RowsPart1Item0 : case5RowOk ((35,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock35KeysPart1Item0 : decide (((35,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock35RowsPart1Item1 : case5RowOk ((35,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock35KeysPart1Item1 : decide (((35,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock35RowsPart1Item2 : case5RowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock35KeysPart1Item2 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock35RowsPart1Item3 : case5RowOk ((35,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock35KeysPart1Item3 : decide (((35,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock35RowsPart1 : case5RowsForBlock35Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock35Part1, List.all_cons, List.all_nil, case5SourceBlock35RowsPart1Item0, case5SourceBlock35RowsPart1Item1, case5SourceBlock35RowsPart1Item2, case5SourceBlock35RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock35KeysPart1 :
    case5RowsForBlock35Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock35KeysPart1Item0 (case5BoolAndTrue case5SourceBlock35KeysPart1Item1 (case5BoolAndTrue case5SourceBlock35KeysPart1Item2 (case5BoolAndTrue case5SourceBlock35KeysPart1Item3 rfl))))

private theorem case5SourceBlock35RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry13.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry14.2)) && ((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry21.2))) && (((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 35) case5BEntry44.2)))) = true := by decide +kernel

theorem case5SourceBlock35RowsPart2Item0 : case5RowOk ((35,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock35KeysPart2Item0 : decide (((35,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock35RowsPart2Item1 : case5RowOk ((35,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock35KeysPart2Item1 : decide (((35,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock35RowsPart2Item2 : case5RowOk ((35,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock35KeysPart2Item2 : decide (((35,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock35RowsPart2Item3 : case5RowOk ((35,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock35KeysPart2Item3 : decide (((35,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock35RowsPart2 : case5RowsForBlock35Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock35Part2, List.all_cons, List.all_nil, case5SourceBlock35RowsPart2Item0, case5SourceBlock35RowsPart2Item1, case5SourceBlock35RowsPart2Item2, case5SourceBlock35RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock35KeysPart2 :
    case5RowsForBlock35Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock35KeysPart2Item0 (case5BoolAndTrue case5SourceBlock35KeysPart2Item1 (case5BoolAndTrue case5SourceBlock35KeysPart2Item2 (case5BoolAndTrue case5SourceBlock35KeysPart2Item3 rfl))))

theorem case5SourceBlock35RowsPart3Item0 : case5RowOk ((35,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock35KeysPart3Item0 : decide (((35,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock35RowsPart3Item1 : case5RowOk ((35,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock35KeysPart3Item1 : decide (((35,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock35RowsPart3Item2 : case5RowOk ((35,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock35KeysPart3Item2 : decide (((35,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock35RowsPart3Item3 : case5RowOk ((35,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((35,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock35RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock35KeysPart3Item3 : decide (((35,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((35,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock35RowsPart3 : case5RowsForBlock35Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock35Part3, List.all_cons, List.all_nil, case5SourceBlock35RowsPart3Item0, case5SourceBlock35RowsPart3Item1, case5SourceBlock35RowsPart3Item2, case5SourceBlock35RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock35KeysPart3 :
    case5RowsForBlock35Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((35,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock35KeysPart3Item0 (case5BoolAndTrue case5SourceBlock35KeysPart3Item1 (case5BoolAndTrue case5SourceBlock35KeysPart3Item2 (case5BoolAndTrue case5SourceBlock35KeysPart3Item3 rfl))))

theorem case5SourceBlock35Rows :
    case5RangeCheck case5ActualBlockRowsOK 35 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock35.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock35RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock35RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock35RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock35RowsPart0 p hp

theorem case5SourceBlock35Keys :
    case5RangeCheck case5ActualBlockKeysOK 35 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock35.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock35KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock35KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock35KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock35KeysPart0 p hp


theorem case5SourceBlock36Enum :
    case5RangeCheck case5RowBlockCheck 36 1 = true :=
  case5BoundedRows_check 36 (by decide +kernel)

private theorem case5SourceBlock36RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry0.2) && ((sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry1.2) && (sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry2.2))) && (((sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry3.2) && (sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 36) case5BEntry88.2)))) = true := by decide +kernel

theorem case5SourceBlock36RowsPart0Item0 : case5RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).1).1)
theorem case5SourceBlock36KeysPart0Item0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock36RowsPart0Item1 : case5RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock36KeysPart0Item1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock36RowsPart0Item2 : case5RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock36KeysPart0Item2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock36RowsPart0Item3 : case5RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock36KeysPart0Item3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock36RowsPart0 : case5RowsForBlock36Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock36Part0, List.all_cons, List.all_nil, case5SourceBlock36RowsPart0Item0, case5SourceBlock36RowsPart0Item1, case5SourceBlock36RowsPart0Item2, case5SourceBlock36RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock36KeysPart0 :
    case5RowsForBlock36Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock36KeysPart0Item0 (case5BoolAndTrue case5SourceBlock36KeysPart0Item1 (case5BoolAndTrue case5SourceBlock36KeysPart0Item2 (case5BoolAndTrue case5SourceBlock36KeysPart0Item3 rfl))))

theorem case5SourceBlock36RowsPart1Item0 : case5RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock36KeysPart1Item0 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock36RowsPart1Item1 : case5RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock36KeysPart1Item1 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock36RowsPart1Item2 : case5RowOk ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock36RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock36KeysPart1Item2 : decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock36RowsPart1 : case5RowsForBlock36Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock36Part1, List.all_cons, List.all_nil, case5SourceBlock36RowsPart1Item0, case5SourceBlock36RowsPart1Item1, case5SourceBlock36RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock36KeysPart1 :
    case5RowsForBlock36Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock36KeysPart1Item0 (case5BoolAndTrue case5SourceBlock36KeysPart1Item1 (case5BoolAndTrue case5SourceBlock36KeysPart1Item2 rfl)))

theorem case5SourceBlock36Rows :
    case5RangeCheck case5ActualBlockRowsOK 36 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock36.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock36RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock36RowsPart0 p hp

theorem case5SourceBlock36Keys :
    case5RangeCheck case5ActualBlockKeysOK 36 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock36.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock36KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock36KeysPart0 p hp


theorem case5SourceBlock37Enum :
    case5RangeCheck case5RowBlockCheck 37 1 = true :=
  case5BoundedRows_check 37 (by decide +kernel)

private theorem case5SourceBlock37RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 37) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 37) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 37) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 37) case5BEntry89.2))) = true := by decide +kernel

theorem case5SourceBlock37RowsPart0Item0 : case5RowOk ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock37RowsPart0Item0_batch).1).1)
theorem case5SourceBlock37KeysPart0Item0 : decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock37RowsPart0Item1 : case5RowOk ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock37RowsPart0Item0_batch).1).2)
theorem case5SourceBlock37KeysPart0Item1 : decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock37RowsPart0Item2 : case5RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock37RowsPart0Item0_batch).2).1)
theorem case5SourceBlock37KeysPart0Item2 : decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock37RowsPart0Item3 : case5RowOk ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock37RowsPart0Item0_batch).2).2)
theorem case5SourceBlock37KeysPart0Item3 : decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock37RowsPart0 : case5RowsForBlock37Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock37Part0, List.all_cons, List.all_nil, case5SourceBlock37RowsPart0Item0, case5SourceBlock37RowsPart0Item1, case5SourceBlock37RowsPart0Item2, case5SourceBlock37RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock37KeysPart0 :
    case5RowsForBlock37Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock37KeysPart0Item0 (case5BoolAndTrue case5SourceBlock37KeysPart0Item1 (case5BoolAndTrue case5SourceBlock37KeysPart0Item2 (case5BoolAndTrue case5SourceBlock37KeysPart0Item3 rfl))))

theorem case5SourceBlock37Rows :
    case5RangeCheck case5ActualBlockRowsOK 37 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock37.all case5RowOk) = true
  exact case5SourceBlock37RowsPart0

theorem case5SourceBlock37Keys :
    case5RangeCheck case5ActualBlockKeysOK 37 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock37.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock37KeysPart0


theorem case5SourceBlock38Enum :
    case5RangeCheck case5RowBlockCheck 38 1 = true :=
  case5BoundedRows_check 38 (by decide +kernel)

private theorem case5SourceBlock38RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 38) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 38) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 38) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 38) case5BEntry93.2))) = true := by decide +kernel

theorem case5SourceBlock38RowsPart0Item0 : case5RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock38RowsPart0Item0_batch).1).1)
theorem case5SourceBlock38KeysPart0Item0 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock38RowsPart0Item1 : case5RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock38RowsPart0Item0_batch).1).2)
theorem case5SourceBlock38KeysPart0Item1 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock38RowsPart0Item2 : case5RowOk ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock38RowsPart0Item0_batch).2).1)
theorem case5SourceBlock38KeysPart0Item2 : decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock38RowsPart0Item3 : case5RowOk ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock38RowsPart0Item0_batch).2).2)
theorem case5SourceBlock38KeysPart0Item3 : decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock38RowsPart0 : case5RowsForBlock38Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock38Part0, List.all_cons, List.all_nil, case5SourceBlock38RowsPart0Item0, case5SourceBlock38RowsPart0Item1, case5SourceBlock38RowsPart0Item2, case5SourceBlock38RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock38KeysPart0 :
    case5RowsForBlock38Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock38KeysPart0Item0 (case5BoolAndTrue case5SourceBlock38KeysPart0Item1 (case5BoolAndTrue case5SourceBlock38KeysPart0Item2 (case5BoolAndTrue case5SourceBlock38KeysPart0Item3 rfl))))

theorem case5SourceBlock38Rows :
    case5RangeCheck case5ActualBlockRowsOK 38 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock38.all case5RowOk) = true
  exact case5SourceBlock38RowsPart0

theorem case5SourceBlock38Keys :
    case5RangeCheck case5ActualBlockKeysOK 38 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock38.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock38KeysPart0


theorem case5SourceBlock39Enum :
    case5RangeCheck case5RowBlockCheck 39 1 = true :=
  case5BoundedRows_check 39 (by decide +kernel)

private theorem case5SourceBlock39RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry88.2) && ((sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry90.2))) && ((sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry91.2) && ((sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 39) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock39RowsPart0Item0 : case5RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).1).1)
theorem case5SourceBlock39KeysPart0Item0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock39RowsPart0Item1 : case5RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock39KeysPart0Item1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock39RowsPart0Item2 : case5RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock39KeysPart0Item2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock39RowsPart0Item3 : case5RowOk ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).2).1)
theorem case5SourceBlock39KeysPart0Item3 : decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock39RowsPart0 : case5RowsForBlock39Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock39Part0, List.all_cons, List.all_nil, case5SourceBlock39RowsPart0Item0, case5SourceBlock39RowsPart0Item1, case5SourceBlock39RowsPart0Item2, case5SourceBlock39RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock39KeysPart0 :
    case5RowsForBlock39Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock39KeysPart0Item0 (case5BoolAndTrue case5SourceBlock39KeysPart0Item1 (case5BoolAndTrue case5SourceBlock39KeysPart0Item2 (case5BoolAndTrue case5SourceBlock39KeysPart0Item3 rfl))))

theorem case5SourceBlock39RowsPart1Item0 : case5RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock39KeysPart1Item0 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock39RowsPart1Item1 : case5RowOk ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock39RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock39KeysPart1Item1 : decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock39RowsPart1 : case5RowsForBlock39Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock39Part1, List.all_cons, List.all_nil, case5SourceBlock39RowsPart1Item0, case5SourceBlock39RowsPart1Item1, Bool.true_and]

theorem case5SourceBlock39KeysPart1 :
    case5RowsForBlock39Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock39KeysPart1Item0 (case5BoolAndTrue case5SourceBlock39KeysPart1Item1 rfl))

theorem case5SourceBlock39Rows :
    case5RangeCheck case5ActualBlockRowsOK 39 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock39.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock39RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock39RowsPart0 p hp

theorem case5SourceBlock39Keys :
    case5RangeCheck case5ActualBlockKeysOK 39 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock39.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock39KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock39KeysPart0 p hp


theorem case5SourceBlock40Enum :
    case5RangeCheck case5RowBlockCheck 40 1 = true :=
  case5BoundedRows_check 40 (by decide +kernel)

private theorem case5SourceBlock40RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock40RowsPart0Item0 : case5RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock40KeysPart0Item0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock40RowsPart0Item1 : case5RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock40KeysPart0Item1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock40RowsPart0Item2 : case5RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock40KeysPart0Item2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock40RowsPart0Item3 : case5RowOk ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock40KeysPart0Item3 : decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock40RowsPart0 : case5RowsForBlock40Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock40Part0, List.all_cons, List.all_nil, case5SourceBlock40RowsPart0Item0, case5SourceBlock40RowsPart0Item1, case5SourceBlock40RowsPart0Item2, case5SourceBlock40RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock40KeysPart0 :
    case5RowsForBlock40Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock40KeysPart0Item0 (case5BoolAndTrue case5SourceBlock40KeysPart0Item1 (case5BoolAndTrue case5SourceBlock40KeysPart0Item2 (case5BoolAndTrue case5SourceBlock40KeysPart0Item3 rfl))))

theorem case5SourceBlock40RowsPart1Item0 : case5RowOk ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock40KeysPart1Item0 : decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock40RowsPart1Item1 : case5RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock40KeysPart1Item1 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock40RowsPart1Item2 : case5RowOk ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock40KeysPart1Item2 : decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock40RowsPart1Item3 : case5RowOk ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock40RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock40KeysPart1Item3 : decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock40RowsPart1 : case5RowsForBlock40Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock40Part1, List.all_cons, List.all_nil, case5SourceBlock40RowsPart1Item0, case5SourceBlock40RowsPart1Item1, case5SourceBlock40RowsPart1Item2, case5SourceBlock40RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock40KeysPart1 :
    case5RowsForBlock40Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock40KeysPart1Item0 (case5BoolAndTrue case5SourceBlock40KeysPart1Item1 (case5BoolAndTrue case5SourceBlock40KeysPart1Item2 (case5BoolAndTrue case5SourceBlock40KeysPart1Item3 rfl))))

private theorem case5SourceBlock40RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 40) case5BEntry112.2)) = true := by decide +kernel

theorem case5SourceBlock40RowsPart2Item0 : case5RowOk ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock40RowsPart2Item0_batch).1)
theorem case5SourceBlock40KeysPart2Item0 : decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock40RowsPart2Item1 : case5RowOk ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock40RowsPart2Item0_batch).2)
theorem case5SourceBlock40KeysPart2Item1 : decide (((40,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((40,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock40RowsPart2 : case5RowsForBlock40Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock40Part2, List.all_cons, List.all_nil, case5SourceBlock40RowsPart2Item0, case5SourceBlock40RowsPart2Item1, Bool.true_and]

theorem case5SourceBlock40KeysPart2 :
    case5RowsForBlock40Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((40,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock40KeysPart2Item0 (case5BoolAndTrue case5SourceBlock40KeysPart2Item1 rfl))

theorem case5SourceBlock40Rows :
    case5RangeCheck case5ActualBlockRowsOK 40 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock40.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock40RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock40RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock40RowsPart0 p hp

theorem case5SourceBlock40Keys :
    case5RangeCheck case5ActualBlockKeysOK 40 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock40.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock40KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock40KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock40KeysPart0 p hp


theorem case5SourceBlock41Enum :
    case5RangeCheck case5RowBlockCheck 41 1 = true :=
  case5BoundedRows_check 41 (by decide +kernel)

private theorem case5SourceBlock41RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock41RowsPart0Item0 : case5RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock41KeysPart0Item0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock41RowsPart0Item1 : case5RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock41KeysPart0Item1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock41RowsPart0Item2 : case5RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock41KeysPart0Item2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock41RowsPart0Item3 : case5RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock41KeysPart0Item3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock41RowsPart0 : case5RowsForBlock41Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock41Part0, List.all_cons, List.all_nil, case5SourceBlock41RowsPart0Item0, case5SourceBlock41RowsPart0Item1, case5SourceBlock41RowsPart0Item2, case5SourceBlock41RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock41KeysPart0 :
    case5RowsForBlock41Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock41KeysPart0Item0 (case5BoolAndTrue case5SourceBlock41KeysPart0Item1 (case5BoolAndTrue case5SourceBlock41KeysPart0Item2 (case5BoolAndTrue case5SourceBlock41KeysPart0Item3 rfl))))

theorem case5SourceBlock41RowsPart1Item0 : case5RowOk ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock41KeysPart1Item0 : decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock41RowsPart1Item1 : case5RowOk ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock41KeysPart1Item1 : decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock41RowsPart1Item2 : case5RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock41KeysPart1Item2 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock41RowsPart1Item3 : case5RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock41KeysPart1Item3 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock41RowsPart1 : case5RowsForBlock41Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock41Part1, List.all_cons, List.all_nil, case5SourceBlock41RowsPart1Item0, case5SourceBlock41RowsPart1Item1, case5SourceBlock41RowsPart1Item2, case5SourceBlock41RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock41KeysPart1 :
    case5RowsForBlock41Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock41KeysPart1Item0 (case5BoolAndTrue case5SourceBlock41KeysPart1Item1 (case5BoolAndTrue case5SourceBlock41KeysPart1Item2 (case5BoolAndTrue case5SourceBlock41KeysPart1Item3 rfl))))

private theorem case5SourceBlock41RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry100.2))) && (((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry113.2)) && ((sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 41) case5BEntry123.2)))) = true := by decide +kernel

theorem case5SourceBlock41RowsPart2Item0 : case5RowOk ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock41KeysPart2Item0 : decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock41RowsPart2Item1 : case5RowOk ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock41KeysPart2Item1 : decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock41RowsPart2Item2 : case5RowOk ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock41KeysPart2Item2 : decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock41RowsPart2Item3 : case5RowOk ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock41KeysPart2Item3 : decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock41RowsPart2 : case5RowsForBlock41Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock41Part2, List.all_cons, List.all_nil, case5SourceBlock41RowsPart2Item0, case5SourceBlock41RowsPart2Item1, case5SourceBlock41RowsPart2Item2, case5SourceBlock41RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock41KeysPart2 :
    case5RowsForBlock41Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock41KeysPart2Item0 (case5BoolAndTrue case5SourceBlock41KeysPart2Item1 (case5BoolAndTrue case5SourceBlock41KeysPart2Item2 (case5BoolAndTrue case5SourceBlock41KeysPart2Item3 rfl))))

theorem case5SourceBlock41RowsPart3Item0 : case5RowOk ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock41KeysPart3Item0 : decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock41RowsPart3Item1 : case5RowOk ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock41KeysPart3Item1 : decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock41RowsPart3Item2 : case5RowOk ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock41KeysPart3Item2 : decide (((41,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock41RowsPart3Item3 : case5RowOk ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock41RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock41KeysPart3Item3 : decide (((41,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((41,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock41RowsPart3 : case5RowsForBlock41Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock41Part3, List.all_cons, List.all_nil, case5SourceBlock41RowsPart3Item0, case5SourceBlock41RowsPart3Item1, case5SourceBlock41RowsPart3Item2, case5SourceBlock41RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock41KeysPart3 :
    case5RowsForBlock41Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock41KeysPart3Item0 (case5BoolAndTrue case5SourceBlock41KeysPart3Item1 (case5BoolAndTrue case5SourceBlock41KeysPart3Item2 (case5BoolAndTrue case5SourceBlock41KeysPart3Item3 rfl))))

theorem case5SourceBlock41Rows :
    case5RangeCheck case5ActualBlockRowsOK 41 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock41.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock41RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock41RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock41RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock41RowsPart0 p hp

theorem case5SourceBlock41Keys :
    case5RangeCheck case5ActualBlockKeysOK 41 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock41.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock41KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock41KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock41KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock41KeysPart0 p hp


theorem case5SourceBlock42Enum :
    case5RangeCheck case5RowBlockCheck 42 1 = true :=
  case5BoundedRows_check 42 (by decide +kernel)

private theorem case5SourceBlock42RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry13.2)))) = true := by decide +kernel

theorem case5SourceBlock42RowsPart0Item0 : case5RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock42KeysPart0Item0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock42RowsPart0Item1 : case5RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock42KeysPart0Item1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock42RowsPart0Item2 : case5RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock42KeysPart0Item2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock42RowsPart0Item3 : case5RowOk ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock42KeysPart0Item3 : decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock42RowsPart0 : case5RowsForBlock42Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock42Part0, List.all_cons, List.all_nil, case5SourceBlock42RowsPart0Item0, case5SourceBlock42RowsPart0Item1, case5SourceBlock42RowsPart0Item2, case5SourceBlock42RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock42KeysPart0 :
    case5RowsForBlock42Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock42KeysPart0Item0 (case5BoolAndTrue case5SourceBlock42KeysPart0Item1 (case5BoolAndTrue case5SourceBlock42KeysPart0Item2 (case5BoolAndTrue case5SourceBlock42KeysPart0Item3 rfl))))

theorem case5SourceBlock42RowsPart1Item0 : case5RowOk ((42,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock42KeysPart1Item0 : decide (((42,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock42RowsPart1Item1 : case5RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock42KeysPart1Item1 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock42RowsPart1Item2 : case5RowOk ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock42KeysPart1Item2 : decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock42RowsPart1Item3 : case5RowOk ((42,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock42KeysPart1Item3 : decide (((42,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock42RowsPart1 : case5RowsForBlock42Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock42Part1, List.all_cons, List.all_nil, case5SourceBlock42RowsPart1Item0, case5SourceBlock42RowsPart1Item1, case5SourceBlock42RowsPart1Item2, case5SourceBlock42RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock42KeysPart1 :
    case5RowsForBlock42Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock42KeysPart1Item0 (case5BoolAndTrue case5SourceBlock42KeysPart1Item1 (case5BoolAndTrue case5SourceBlock42KeysPart1Item2 (case5BoolAndTrue case5SourceBlock42KeysPart1Item3 rfl))))

private theorem case5SourceBlock42RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry20.2) && ((sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 42) case5BEntry37.2))) = true := by decide +kernel

theorem case5SourceBlock42RowsPart2Item0 : case5RowOk ((42,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock42RowsPart2Item0_batch).1)
theorem case5SourceBlock42KeysPart2Item0 : decide (((42,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock42RowsPart2Item1 : case5RowOk ((42,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart2Item0_batch).2).1)
theorem case5SourceBlock42KeysPart2Item1 : decide (((42,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock42RowsPart2Item2 : case5RowOk ((42,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((42,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock42RowsPart2Item0_batch).2).2)
theorem case5SourceBlock42KeysPart2Item2 : decide (((42,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((42,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock42RowsPart2 : case5RowsForBlock42Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock42Part2, List.all_cons, List.all_nil, case5SourceBlock42RowsPart2Item0, case5SourceBlock42RowsPart2Item1, case5SourceBlock42RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock42KeysPart2 :
    case5RowsForBlock42Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((42,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock42KeysPart2Item0 (case5BoolAndTrue case5SourceBlock42KeysPart2Item1 (case5BoolAndTrue case5SourceBlock42KeysPart2Item2 rfl)))

theorem case5SourceBlock42Rows :
    case5RangeCheck case5ActualBlockRowsOK 42 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock42.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock42RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock42RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock42RowsPart0 p hp

theorem case5SourceBlock42Keys :
    case5RangeCheck case5ActualBlockKeysOK 42 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock42.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock42KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock42KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock42KeysPart0 p hp


theorem case5SourceBlock43Enum :
    case5RangeCheck case5RowBlockCheck 43 1 = true :=
  case5BoundedRows_check 43 (by decide +kernel)

private theorem case5SourceBlock43RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 43) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 43) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 43) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 43) case5BEntry11.2))) = true := by decide +kernel

theorem case5SourceBlock43RowsPart0Item0 : case5RowOk ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock43RowsPart0Item0_batch).1).1)
theorem case5SourceBlock43KeysPart0Item0 : decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock43RowsPart0Item1 : case5RowOk ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock43RowsPart0Item0_batch).1).2)
theorem case5SourceBlock43KeysPart0Item1 : decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock43RowsPart0Item2 : case5RowOk ((43,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((43,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock43RowsPart0Item0_batch).2).1)
theorem case5SourceBlock43KeysPart0Item2 : decide (((43,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((43,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock43RowsPart0Item3 : case5RowOk ((43,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((43,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock43RowsPart0Item0_batch).2).2)
theorem case5SourceBlock43KeysPart0Item3 : decide (((43,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((43,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock43RowsPart0 : case5RowsForBlock43Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock43Part0, List.all_cons, List.all_nil, case5SourceBlock43RowsPart0Item0, case5SourceBlock43RowsPart0Item1, case5SourceBlock43RowsPart0Item2, case5SourceBlock43RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock43KeysPart0 :
    case5RowsForBlock43Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((43,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((43,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock43KeysPart0Item0 (case5BoolAndTrue case5SourceBlock43KeysPart0Item1 (case5BoolAndTrue case5SourceBlock43KeysPart0Item2 (case5BoolAndTrue case5SourceBlock43KeysPart0Item3 rfl))))

theorem case5SourceBlock43Rows :
    case5RangeCheck case5ActualBlockRowsOK 43 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock43.all case5RowOk) = true
  exact case5SourceBlock43RowsPart0

theorem case5SourceBlock43Keys :
    case5RangeCheck case5ActualBlockKeysOK 43 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock43.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock43KeysPart0


theorem case5SourceBlock44Enum :
    case5RangeCheck case5RowBlockCheck 44 1 = true :=
  case5BoundedRows_check 44 (by decide +kernel)

private theorem case5SourceBlock44RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 44) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 44) case5BEntry88.2)) = true := by decide +kernel

theorem case5SourceBlock44RowsPart0Item0 : case5RowOk ((44,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((44,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock44RowsPart0Item0_batch).1)
theorem case5SourceBlock44KeysPart0Item0 : decide (((44,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((44,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock44RowsPart0Item1 : case5RowOk ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock44RowsPart0Item0_batch).2)
theorem case5SourceBlock44KeysPart0Item1 : decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock44RowsPart0 : case5RowsForBlock44Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock44Part0, List.all_cons, List.all_nil, case5SourceBlock44RowsPart0Item0, case5SourceBlock44RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock44KeysPart0 :
    case5RowsForBlock44Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((44,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock44KeysPart0Item0 (case5BoolAndTrue case5SourceBlock44KeysPart0Item1 rfl))

theorem case5SourceBlock44Rows :
    case5RangeCheck case5ActualBlockRowsOK 44 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock44.all case5RowOk) = true
  exact case5SourceBlock44RowsPart0

theorem case5SourceBlock44Keys :
    case5RangeCheck case5ActualBlockKeysOK 44 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock44.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock44KeysPart0


theorem case5SourceBlock45Enum :
    case5RangeCheck case5RowBlockCheck 45 1 = true :=
  case5BoundedRows_check 45 (by decide +kernel)

private theorem case5SourceBlock45RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 45) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 45) case5BEntry89.2)) = true := by decide +kernel

theorem case5SourceBlock45RowsPart0Item0 : case5RowOk ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock45RowsPart0Item0_batch).1)
theorem case5SourceBlock45KeysPart0Item0 : decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock45RowsPart0Item1 : case5RowOk ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock45RowsPart0Item0_batch).2)
theorem case5SourceBlock45KeysPart0Item1 : decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock45RowsPart0 : case5RowsForBlock45Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock45Part0, List.all_cons, List.all_nil, case5SourceBlock45RowsPart0Item0, case5SourceBlock45RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock45KeysPart0 :
    case5RowsForBlock45Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock45KeysPart0Item0 (case5BoolAndTrue case5SourceBlock45KeysPart0Item1 rfl))

theorem case5SourceBlock45Rows :
    case5RangeCheck case5ActualBlockRowsOK 45 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock45.all case5RowOk) = true
  exact case5SourceBlock45RowsPart0

theorem case5SourceBlock45Keys :
    case5RangeCheck case5ActualBlockKeysOK 45 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock45.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock45KeysPart0


theorem case5SourceBlock46Enum :
    case5RangeCheck case5RowBlockCheck 46 1 = true :=
  case5BoundedRows_check 46 (by decide +kernel)

private theorem case5SourceBlock46RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 46) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 46) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 46) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 46) case5BEntry93.2))) = true := by decide +kernel

theorem case5SourceBlock46RowsPart0Item0 : case5RowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock46RowsPart0Item0_batch).1).1)
theorem case5SourceBlock46KeysPart0Item0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock46RowsPart0Item1 : case5RowOk ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock46RowsPart0Item0_batch).1).2)
theorem case5SourceBlock46KeysPart0Item1 : decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock46RowsPart0Item2 : case5RowOk ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock46RowsPart0Item0_batch).2).1)
theorem case5SourceBlock46KeysPart0Item2 : decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock46RowsPart0Item3 : case5RowOk ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock46RowsPart0Item0_batch).2).2)
theorem case5SourceBlock46KeysPart0Item3 : decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock46RowsPart0 : case5RowsForBlock46Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock46Part0, List.all_cons, List.all_nil, case5SourceBlock46RowsPart0Item0, case5SourceBlock46RowsPart0Item1, case5SourceBlock46RowsPart0Item2, case5SourceBlock46RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock46KeysPart0 :
    case5RowsForBlock46Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock46KeysPart0Item0 (case5BoolAndTrue case5SourceBlock46KeysPart0Item1 (case5BoolAndTrue case5SourceBlock46KeysPart0Item2 (case5BoolAndTrue case5SourceBlock46KeysPart0Item3 rfl))))

theorem case5SourceBlock46Rows :
    case5RangeCheck case5ActualBlockRowsOK 46 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock46.all case5RowOk) = true
  exact case5SourceBlock46RowsPart0

theorem case5SourceBlock46Keys :
    case5RangeCheck case5ActualBlockKeysOK 46 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock46.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock46KeysPart0

end Conjectures.Erdos.P931.FourThree
