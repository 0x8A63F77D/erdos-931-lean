module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock27Enum :
    case5RangeCheck case5RowBlockCheck 27 1 = true :=
  case5BoundedRows_check 27 (by decide +kernel)

private theorem case5SourceBlock27RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock27RowsPart0Item0 : case5RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock27KeysPart0Item0 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock27RowsPart0Item1 : case5RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock27KeysPart0Item1 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock27RowsPart0Item2 : case5RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock27KeysPart0Item2 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock27RowsPart0Item3 : case5RowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock27KeysPart0Item3 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock27RowsPart0 : case5RowsForBlock27Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part0, List.all_cons, List.all_nil, case5SourceBlock27RowsPart0Item0, case5SourceBlock27RowsPart0Item1, case5SourceBlock27RowsPart0Item2, case5SourceBlock27RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart0 :
    case5RowsForBlock27Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart0Item0 (case5BoolAndTrue case5SourceBlock27KeysPart0Item1 (case5BoolAndTrue case5SourceBlock27KeysPart0Item2 (case5BoolAndTrue case5SourceBlock27KeysPart0Item3 rfl))))

theorem case5SourceBlock27RowsPart1Item0 : case5RowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock27KeysPart1Item0 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock27RowsPart1Item1 : case5RowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock27KeysPart1Item1 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock27RowsPart1Item2 : case5RowOk ((27,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock27KeysPart1Item2 : decide (((27,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock27RowsPart1Item3 : case5RowOk ((27,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock27KeysPart1Item3 : decide (((27,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock27RowsPart1 : case5RowsForBlock27Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part1, List.all_cons, List.all_nil, case5SourceBlock27RowsPart1Item0, case5SourceBlock27RowsPart1Item1, case5SourceBlock27RowsPart1Item2, case5SourceBlock27RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart1 :
    case5RowsForBlock27Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart1Item0 (case5BoolAndTrue case5SourceBlock27KeysPart1Item1 (case5BoolAndTrue case5SourceBlock27KeysPart1Item2 (case5BoolAndTrue case5SourceBlock27KeysPart1Item3 rfl))))

private theorem case5SourceBlock27RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry94.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry99.2))) && (((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry109.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry100.2)))) = true := by decide +kernel

theorem case5SourceBlock27RowsPart2Item0 : case5RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock27KeysPart2Item0 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock27RowsPart2Item1 : case5RowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock27KeysPart2Item1 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock27RowsPart2Item2 : case5RowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock27KeysPart2Item2 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock27RowsPart2Item3 : case5RowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock27KeysPart2Item3 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock27RowsPart2 : case5RowsForBlock27Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part2, List.all_cons, List.all_nil, case5SourceBlock27RowsPart2Item0, case5SourceBlock27RowsPart2Item1, case5SourceBlock27RowsPart2Item2, case5SourceBlock27RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart2 :
    case5RowsForBlock27Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart2Item0 (case5BoolAndTrue case5SourceBlock27KeysPart2Item1 (case5BoolAndTrue case5SourceBlock27KeysPart2Item2 (case5BoolAndTrue case5SourceBlock27KeysPart2Item3 rfl))))

theorem case5SourceBlock27RowsPart3Item0 : case5RowOk ((27,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock27KeysPart3Item0 : decide (((27,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock27RowsPart3Item1 : case5RowOk ((27,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock27KeysPart3Item1 : decide (((27,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock27RowsPart3Item2 : case5RowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock27KeysPart3Item2 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock27RowsPart3Item3 : case5RowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock27KeysPart3Item3 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock27RowsPart3 : case5RowsForBlock27Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part3, List.all_cons, List.all_nil, case5SourceBlock27RowsPart3Item0, case5SourceBlock27RowsPart3Item1, case5SourceBlock27RowsPart3Item2, case5SourceBlock27RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart3 :
    case5RowsForBlock27Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart3Item0 (case5BoolAndTrue case5SourceBlock27KeysPart3Item1 (case5BoolAndTrue case5SourceBlock27KeysPart3Item2 (case5BoolAndTrue case5SourceBlock27KeysPart3Item3 rfl))))

private theorem case5SourceBlock27RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry110.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry111.2))) && (((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry113.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry122.2)))) = true := by decide +kernel

theorem case5SourceBlock27RowsPart4Item0 : case5RowOk ((27,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock27KeysPart4Item0 : decide (((27,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock27RowsPart4Item1 : case5RowOk ((27,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock27KeysPart4Item1 : decide (((27,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock27RowsPart4Item2 : case5RowOk ((27,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock27KeysPart4Item2 : decide (((27,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock27RowsPart4Item3 : case5RowOk ((27,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock27KeysPart4Item3 : decide (((27,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock27RowsPart4 : case5RowsForBlock27Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part4, List.all_cons, List.all_nil, case5SourceBlock27RowsPart4Item0, case5SourceBlock27RowsPart4Item1, case5SourceBlock27RowsPart4Item2, case5SourceBlock27RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart4 :
    case5RowsForBlock27Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart4Item0 (case5BoolAndTrue case5SourceBlock27KeysPart4Item1 (case5BoolAndTrue case5SourceBlock27KeysPart4Item2 (case5BoolAndTrue case5SourceBlock27KeysPart4Item3 rfl))))

theorem case5SourceBlock27RowsPart5Item0 : case5RowOk ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock27KeysPart5Item0 : decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock27RowsPart5Item1 : case5RowOk ((27,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock27KeysPart5Item1 : decide (((27,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock27RowsPart5Item2 : case5RowOk ((27,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock27KeysPart5Item2 : decide (((27,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock27RowsPart5Item3 : case5RowOk ((27,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock27KeysPart5Item3 : decide (((27,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock27RowsPart5 : case5RowsForBlock27Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part5, List.all_cons, List.all_nil, case5SourceBlock27RowsPart5Item0, case5SourceBlock27RowsPart5Item1, case5SourceBlock27RowsPart5Item2, case5SourceBlock27RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart5 :
    case5RowsForBlock27Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart5Item0 (case5BoolAndTrue case5SourceBlock27KeysPart5Item1 (case5BoolAndTrue case5SourceBlock27KeysPart5Item2 (case5BoolAndTrue case5SourceBlock27KeysPart5Item3 rfl))))

private theorem case5SourceBlock27RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry134.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry123.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry124.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry136.2))) && (((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry138.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry140.2)) && ((sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry141.2) && (sparseRow (case5LookupBlock case5BlockCache 27) case5BEntry97.2)))) = true := by decide +kernel

theorem case5SourceBlock27RowsPart6Item0 : case5RowOk ((27,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock27KeysPart6Item0 : decide (((27,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134 (by decide))

theorem case5SourceBlock27RowsPart6Item1 : case5RowOk ((27,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock27KeysPart6Item1 : decide (((27,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock27RowsPart6Item2 : case5RowOk ((27,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock27KeysPart6Item2 : decide (((27,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock27RowsPart6Item3 : case5RowOk ((27,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock27KeysPart6Item3 : decide (((27,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136 (by decide))

theorem case5SourceBlock27RowsPart6 : case5RowsForBlock27Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part6, List.all_cons, List.all_nil, case5SourceBlock27RowsPart6Item0, case5SourceBlock27RowsPart6Item1, case5SourceBlock27RowsPart6Item2, case5SourceBlock27RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart6 :
    case5RowsForBlock27Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart6Item0 (case5BoolAndTrue case5SourceBlock27KeysPart6Item1 (case5BoolAndTrue case5SourceBlock27KeysPart6Item2 (case5BoolAndTrue case5SourceBlock27KeysPart6Item3 rfl))))

theorem case5SourceBlock27RowsPart7Item0 : case5RowOk ((27,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock27KeysPart7Item0 : decide (((27,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138 (by decide))

theorem case5SourceBlock27RowsPart7Item1 : case5RowOk ((27,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock27KeysPart7Item1 : decide (((27,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock27RowsPart7Item2 : case5RowOk ((27,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock27KeysPart7Item2 : decide (((27,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141 (by decide))

theorem case5SourceBlock27RowsPart7Item3 : case5RowOk ((27,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((27,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock27RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock27KeysPart7Item3 : decide (((27,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((27,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock27RowsPart7 : case5RowsForBlock27Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock27Part7, List.all_cons, List.all_nil, case5SourceBlock27RowsPart7Item0, case5SourceBlock27RowsPart7Item1, case5SourceBlock27RowsPart7Item2, case5SourceBlock27RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock27KeysPart7 :
    case5RowsForBlock27Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((27,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock27KeysPart7Item0 (case5BoolAndTrue case5SourceBlock27KeysPart7Item1 (case5BoolAndTrue case5SourceBlock27KeysPart7Item2 (case5BoolAndTrue case5SourceBlock27KeysPart7Item3 rfl))))

theorem case5SourceBlock27Rows :
    case5RangeCheck case5ActualBlockRowsOK 27 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock27.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock27RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock27RowsPart0 p hp

theorem case5SourceBlock27Keys :
    case5RangeCheck case5ActualBlockKeysOK 27 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock27.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock27KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock27KeysPart0 p hp


theorem case5SourceBlock28Enum :
    case5RangeCheck case5RowBlockCheck 28 1 = true :=
  case5BoundedRows_check 28 (by decide +kernel)

private theorem case5SourceBlock28RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry5.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry6.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry11.2)))) = true := by decide +kernel

theorem case5SourceBlock28RowsPart0Item0 : case5RowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock28KeysPart0Item0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock28RowsPart0Item1 : case5RowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock28KeysPart0Item1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock28RowsPart0Item2 : case5RowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock28KeysPart0Item2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock28RowsPart0Item3 : case5RowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock28KeysPart0Item3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock28RowsPart0 : case5RowsForBlock28Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part0, List.all_cons, List.all_nil, case5SourceBlock28RowsPart0Item0, case5SourceBlock28RowsPart0Item1, case5SourceBlock28RowsPart0Item2, case5SourceBlock28RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart0 :
    case5RowsForBlock28Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart0Item0 (case5BoolAndTrue case5SourceBlock28KeysPart0Item1 (case5BoolAndTrue case5SourceBlock28KeysPart0Item2 (case5BoolAndTrue case5SourceBlock28KeysPart0Item3 rfl))))

theorem case5SourceBlock28RowsPart1Item0 : case5RowOk ((28,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock28KeysPart1Item0 : decide (((28,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock28RowsPart1Item1 : case5RowOk ((28,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock28KeysPart1Item1 : decide (((28,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry5 case5BEntryMem5 (by decide))

theorem case5SourceBlock28RowsPart1Item2 : case5RowOk ((28,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock28KeysPart1Item2 : decide (((28,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry6 case5BEntryMem6 (by decide))

theorem case5SourceBlock28RowsPart1Item3 : case5RowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock28KeysPart1Item3 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock28RowsPart1 : case5RowsForBlock28Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part1, List.all_cons, List.all_nil, case5SourceBlock28RowsPart1Item0, case5SourceBlock28RowsPart1Item1, case5SourceBlock28RowsPart1Item2, case5SourceBlock28RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart1 :
    case5RowsForBlock28Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart1Item0 (case5BoolAndTrue case5SourceBlock28KeysPart1Item1 (case5BoolAndTrue case5SourceBlock28KeysPart1Item2 (case5BoolAndTrue case5SourceBlock28KeysPart1Item3 rfl))))

private theorem case5SourceBlock28RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry13.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry14.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry15.2))) && (((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry20.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry21.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry22.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry27.2)))) = true := by decide +kernel

theorem case5SourceBlock28RowsPart2Item0 : case5RowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock28KeysPart2Item0 : decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock28RowsPart2Item1 : case5RowOk ((28,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock28KeysPart2Item1 : decide (((28,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock28RowsPart2Item2 : case5RowOk ((28,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock28KeysPart2Item2 : decide (((28,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry14 case5BEntryMem14 (by decide))

theorem case5SourceBlock28RowsPart2Item3 : case5RowOk ((28,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock28KeysPart2Item3 : decide (((28,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry15 case5BEntryMem15 (by decide))

theorem case5SourceBlock28RowsPart2 : case5RowsForBlock28Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part2, List.all_cons, List.all_nil, case5SourceBlock28RowsPart2Item0, case5SourceBlock28RowsPart2Item1, case5SourceBlock28RowsPart2Item2, case5SourceBlock28RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart2 :
    case5RowsForBlock28Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart2Item0 (case5BoolAndTrue case5SourceBlock28KeysPart2Item1 (case5BoolAndTrue case5SourceBlock28KeysPart2Item2 (case5BoolAndTrue case5SourceBlock28KeysPart2Item3 rfl))))

theorem case5SourceBlock28RowsPart3Item0 : case5RowOk ((28,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock28KeysPart3Item0 : decide (((28,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock28RowsPart3Item1 : case5RowOk ((28,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock28KeysPart3Item1 : decide (((28,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry21 case5BEntryMem21 (by decide))

theorem case5SourceBlock28RowsPart3Item2 : case5RowOk ((28,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock28KeysPart3Item2 : decide (((28,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry22 case5BEntryMem22 (by decide))

theorem case5SourceBlock28RowsPart3Item3 : case5RowOk ((28,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock28KeysPart3Item3 : decide (((28,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry27 case5BEntryMem27 (by decide))

theorem case5SourceBlock28RowsPart3 : case5RowsForBlock28Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part3, List.all_cons, List.all_nil, case5SourceBlock28RowsPart3Item0, case5SourceBlock28RowsPart3Item1, case5SourceBlock28RowsPart3Item2, case5SourceBlock28RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart3 :
    case5RowsForBlock28Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart3Item0 (case5BoolAndTrue case5SourceBlock28KeysPart3Item1 (case5BoolAndTrue case5SourceBlock28KeysPart3Item2 (case5BoolAndTrue case5SourceBlock28KeysPart3Item3 rfl))))

private theorem case5SourceBlock28RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry36.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry37.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry38.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry39.2))) && (((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry44.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry45.2)) && ((sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry56.2) && (sparseRow (case5LookupBlock case5BlockCache 28) case5BEntry88.2)))) = true := by decide +kernel

theorem case5SourceBlock28RowsPart4Item0 : case5RowOk ((28,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock28KeysPart4Item0 : decide (((28,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock28RowsPart4Item1 : case5RowOk ((28,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock28KeysPart4Item1 : decide (((28,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry37 case5BEntryMem37 (by decide))

theorem case5SourceBlock28RowsPart4Item2 : case5RowOk ((28,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock28KeysPart4Item2 : decide (((28,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry38 case5BEntryMem38 (by decide))

theorem case5SourceBlock28RowsPart4Item3 : case5RowOk ((28,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock28KeysPart4Item3 : decide (((28,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry39 case5BEntryMem39 (by decide))

theorem case5SourceBlock28RowsPart4 : case5RowsForBlock28Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part4, List.all_cons, List.all_nil, case5SourceBlock28RowsPart4Item0, case5SourceBlock28RowsPart4Item1, case5SourceBlock28RowsPart4Item2, case5SourceBlock28RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart4 :
    case5RowsForBlock28Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart4Item0 (case5BoolAndTrue case5SourceBlock28KeysPart4Item1 (case5BoolAndTrue case5SourceBlock28KeysPart4Item2 (case5BoolAndTrue case5SourceBlock28KeysPart4Item3 rfl))))

theorem case5SourceBlock28RowsPart5Item0 : case5RowOk ((28,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock28KeysPart5Item0 : decide (((28,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry44 case5BEntryMem44 (by decide))

theorem case5SourceBlock28RowsPart5Item1 : case5RowOk ((28,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock28KeysPart5Item1 : decide (((28,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry45 case5BEntryMem45 (by decide))

theorem case5SourceBlock28RowsPart5Item2 : case5RowOk ((28,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock28KeysPart5Item2 : decide (((28,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry56 case5BEntryMem56 (by decide))

theorem case5SourceBlock28RowsPart5Item3 : case5RowOk ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock28RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock28KeysPart5Item3 : decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock28RowsPart5 : case5RowsForBlock28Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock28Part5, List.all_cons, List.all_nil, case5SourceBlock28RowsPart5Item0, case5SourceBlock28RowsPart5Item1, case5SourceBlock28RowsPart5Item2, case5SourceBlock28RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock28KeysPart5 :
    case5RowsForBlock28Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock28KeysPart5Item0 (case5BoolAndTrue case5SourceBlock28KeysPart5Item1 (case5BoolAndTrue case5SourceBlock28KeysPart5Item2 (case5BoolAndTrue case5SourceBlock28KeysPart5Item3 rfl))))

theorem case5SourceBlock28Rows :
    case5RangeCheck case5ActualBlockRowsOK 28 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock28.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock28RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock28RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock28RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock28RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock28RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock28RowsPart0 p hp

theorem case5SourceBlock28Keys :
    case5RangeCheck case5ActualBlockKeysOK 28 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock28.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock28KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock28KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock28KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock28KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock28KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock28KeysPart0 p hp


theorem case5SourceBlock29Enum :
    case5RangeCheck case5RowBlockCheck 29 1 = true :=
  case5BoundedRows_check 29 (by decide +kernel)

private theorem case5SourceBlock29RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry3.2))) && (((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry4.2) && (sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry13.2)))) = true := by decide +kernel

theorem case5SourceBlock29RowsPart0Item0 : case5RowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock29KeysPart0Item0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock29RowsPart0Item1 : case5RowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock29KeysPart0Item1 : decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock29RowsPart0Item2 : case5RowOk ((29,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock29KeysPart0Item2 : decide (((29,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock29RowsPart0Item3 : case5RowOk ((29,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock29KeysPart0Item3 : decide (((29,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock29RowsPart0 : case5RowsForBlock29Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock29Part0, List.all_cons, List.all_nil, case5SourceBlock29RowsPart0Item0, case5SourceBlock29RowsPart0Item1, case5SourceBlock29RowsPart0Item2, case5SourceBlock29RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock29KeysPart0 :
    case5RowsForBlock29Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock29KeysPart0Item0 (case5BoolAndTrue case5SourceBlock29KeysPart0Item1 (case5BoolAndTrue case5SourceBlock29KeysPart0Item2 (case5BoolAndTrue case5SourceBlock29KeysPart0Item3 rfl))))

theorem case5SourceBlock29RowsPart1Item0 : case5RowOk ((29,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock29KeysPart1Item0 : decide (((29,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry4 case5BEntryMem4 (by decide))

theorem case5SourceBlock29RowsPart1Item1 : case5RowOk ((29,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock29KeysPart1Item1 : decide (((29,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock29RowsPart1Item2 : case5RowOk ((29,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock29KeysPart1Item2 : decide (((29,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock29RowsPart1Item3 : case5RowOk ((29,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock29KeysPart1Item3 : decide (((29,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry13 case5BEntryMem13 (by decide))

theorem case5SourceBlock29RowsPart1 : case5RowsForBlock29Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock29Part1, List.all_cons, List.all_nil, case5SourceBlock29RowsPart1Item0, case5SourceBlock29RowsPart1Item1, case5SourceBlock29RowsPart1Item2, case5SourceBlock29RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock29KeysPart1 :
    case5RowsForBlock29Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock29KeysPart1Item0 (case5BoolAndTrue case5SourceBlock29KeysPart1Item1 (case5BoolAndTrue case5SourceBlock29KeysPart1Item2 (case5BoolAndTrue case5SourceBlock29KeysPart1Item3 rfl))))

private theorem case5SourceBlock29RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry20.2) && ((sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 29) case5BEntry89.2))) = true := by decide +kernel

theorem case5SourceBlock29RowsPart2Item0 : case5RowOk ((29,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock29RowsPart2Item0_batch).1)
theorem case5SourceBlock29KeysPart2Item0 : decide (((29,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry20 case5BEntryMem20 (by decide))

theorem case5SourceBlock29RowsPart2Item1 : case5RowOk ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart2Item0_batch).2).1)
theorem case5SourceBlock29KeysPart2Item1 : decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock29RowsPart2Item2 : case5RowOk ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock29RowsPart2Item0_batch).2).2)
theorem case5SourceBlock29KeysPart2Item2 : decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock29RowsPart2 : case5RowsForBlock29Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock29Part2, List.all_cons, List.all_nil, case5SourceBlock29RowsPart2Item0, case5SourceBlock29RowsPart2Item1, case5SourceBlock29RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock29KeysPart2 :
    case5RowsForBlock29Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock29KeysPart2Item0 (case5BoolAndTrue case5SourceBlock29KeysPart2Item1 (case5BoolAndTrue case5SourceBlock29KeysPart2Item2 rfl)))

theorem case5SourceBlock29Rows :
    case5RangeCheck case5ActualBlockRowsOK 29 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock29.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock29RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock29RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock29RowsPart0 p hp

theorem case5SourceBlock29Keys :
    case5RangeCheck case5ActualBlockKeysOK 29 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock29.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock29KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock29KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock29KeysPart0 p hp


theorem case5SourceBlock30Enum :
    case5RangeCheck case5RowBlockCheck 30 1 = true :=
  case5BoundedRows_check 30 (by decide +kernel)

private theorem case5SourceBlock30RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry11.2))) && (((sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 30) case5BEntry93.2)))) = true := by decide +kernel

theorem case5SourceBlock30RowsPart0Item0 : case5RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock30KeysPart0Item0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock30RowsPart0Item1 : case5RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock30KeysPart0Item1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock30RowsPart0Item2 : case5RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock30KeysPart0Item2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock30RowsPart0Item3 : case5RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock30KeysPart0Item3 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock30RowsPart0 : case5RowsForBlock30Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock30Part0, List.all_cons, List.all_nil, case5SourceBlock30RowsPart0Item0, case5SourceBlock30RowsPart0Item1, case5SourceBlock30RowsPart0Item2, case5SourceBlock30RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock30KeysPart0 :
    case5RowsForBlock30Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock30KeysPart0Item0 (case5BoolAndTrue case5SourceBlock30KeysPart0Item1 (case5BoolAndTrue case5SourceBlock30KeysPart0Item2 (case5BoolAndTrue case5SourceBlock30KeysPart0Item3 rfl))))

theorem case5SourceBlock30RowsPart1Item0 : case5RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock30KeysPart1Item0 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock30RowsPart1Item1 : case5RowOk ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock30KeysPart1Item1 : decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock30RowsPart1Item2 : case5RowOk ((30,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock30KeysPart1Item2 : decide (((30,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock30RowsPart1Item3 : case5RowOk ((30,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((30,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock30RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock30KeysPart1Item3 : decide (((30,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((30,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock30RowsPart1 : case5RowsForBlock30Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock30Part1, List.all_cons, List.all_nil, case5SourceBlock30RowsPart1Item0, case5SourceBlock30RowsPart1Item1, case5SourceBlock30RowsPart1Item2, case5SourceBlock30RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock30KeysPart1 :
    case5RowsForBlock30Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock30KeysPart1Item0 (case5BoolAndTrue case5SourceBlock30KeysPart1Item1 (case5BoolAndTrue case5SourceBlock30KeysPart1Item2 (case5BoolAndTrue case5SourceBlock30KeysPart1Item3 rfl))))

theorem case5SourceBlock30Rows :
    case5RangeCheck case5ActualBlockRowsOK 30 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock30.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock30RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock30RowsPart0 p hp

theorem case5SourceBlock30Keys :
    case5RangeCheck case5ActualBlockKeysOK 30 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock30.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock30KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock30KeysPart0 p hp


theorem case5SourceBlock31Enum :
    case5RangeCheck case5RowBlockCheck 31 1 = true :=
  case5BoundedRows_check 31 (by decide +kernel)

private theorem case5SourceBlock31RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry0.2) && ((sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry89.2))) && (((sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry91.2)) && ((sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 31) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock31RowsPart0Item0 : case5RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).1).1)
theorem case5SourceBlock31KeysPart0Item0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock31RowsPart0Item1 : case5RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock31KeysPart0Item1 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock31RowsPart0Item2 : case5RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock31KeysPart0Item2 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock31RowsPart0Item3 : case5RowOk ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock31KeysPart0Item3 : decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock31RowsPart0 : case5RowsForBlock31Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock31Part0, List.all_cons, List.all_nil, case5SourceBlock31RowsPart0Item0, case5SourceBlock31RowsPart0Item1, case5SourceBlock31RowsPart0Item2, case5SourceBlock31RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock31KeysPart0 :
    case5RowsForBlock31Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock31KeysPart0Item0 (case5BoolAndTrue case5SourceBlock31KeysPart0Item1 (case5BoolAndTrue case5SourceBlock31KeysPart0Item2 (case5BoolAndTrue case5SourceBlock31KeysPart0Item3 rfl))))

theorem case5SourceBlock31RowsPart1Item0 : case5RowOk ((31,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock31KeysPart1Item0 : decide (((31,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock31RowsPart1Item1 : case5RowOk ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock31KeysPart1Item1 : decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock31RowsPart1Item2 : case5RowOk ((31,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((31,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock31RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock31KeysPart1Item2 : decide (((31,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((31,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock31RowsPart1 : case5RowsForBlock31Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock31Part1, List.all_cons, List.all_nil, case5SourceBlock31RowsPart1Item0, case5SourceBlock31RowsPart1Item1, case5SourceBlock31RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock31KeysPart1 :
    case5RowsForBlock31Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock31KeysPart1Item0 (case5BoolAndTrue case5SourceBlock31KeysPart1Item1 (case5BoolAndTrue case5SourceBlock31KeysPart1Item2 rfl)))

theorem case5SourceBlock31Rows :
    case5RangeCheck case5ActualBlockRowsOK 31 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock31.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock31RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock31RowsPart0 p hp

theorem case5SourceBlock31Keys :
    case5RangeCheck case5ActualBlockKeysOK 31 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock31.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock31KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock31KeysPart0 p hp


theorem case5SourceBlock32Enum :
    case5RangeCheck case5RowBlockCheck 32 1 = true :=
  case5BoundedRows_check 32 (by decide +kernel)

private theorem case5SourceBlock32RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock32RowsPart0Item0 : case5RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock32KeysPart0Item0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock32RowsPart0Item1 : case5RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock32KeysPart0Item1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock32RowsPart0Item2 : case5RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock32KeysPart0Item2 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock32RowsPart0Item3 : case5RowOk ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock32KeysPart0Item3 : decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock32RowsPart0 : case5RowsForBlock32Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock32Part0, List.all_cons, List.all_nil, case5SourceBlock32RowsPart0Item0, case5SourceBlock32RowsPart0Item1, case5SourceBlock32RowsPart0Item2, case5SourceBlock32RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock32KeysPart0 :
    case5RowsForBlock32Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock32KeysPart0Item0 (case5BoolAndTrue case5SourceBlock32KeysPart0Item1 (case5BoolAndTrue case5SourceBlock32KeysPart0Item2 (case5BoolAndTrue case5SourceBlock32KeysPart0Item3 rfl))))

theorem case5SourceBlock32RowsPart1Item0 : case5RowOk ((32,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock32KeysPart1Item0 : decide (((32,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock32RowsPart1Item1 : case5RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock32KeysPart1Item1 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock32RowsPart1Item2 : case5RowOk ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock32KeysPart1Item2 : decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock32RowsPart1Item3 : case5RowOk ((32,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock32RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock32KeysPart1Item3 : decide (((32,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock32RowsPart1 : case5RowsForBlock32Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock32Part1, List.all_cons, List.all_nil, case5SourceBlock32RowsPart1Item0, case5SourceBlock32RowsPart1Item1, case5SourceBlock32RowsPart1Item2, case5SourceBlock32RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock32KeysPart1 :
    case5RowsForBlock32Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock32KeysPart1Item0 (case5BoolAndTrue case5SourceBlock32KeysPart1Item1 (case5BoolAndTrue case5SourceBlock32KeysPart1Item2 (case5BoolAndTrue case5SourceBlock32KeysPart1Item3 rfl))))

private theorem case5SourceBlock32RowsPart2Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 32) case5BEntry96.2) = true := by decide +kernel

theorem case5SourceBlock32RowsPart2Item0 : case5RowOk ((32,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((32,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero case5SourceBlock32RowsPart2Item0_batch)
theorem case5SourceBlock32KeysPart2Item0 : decide (((32,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((32,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock32RowsPart2 : case5RowsForBlock32Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock32Part2, List.all_cons, List.all_nil, case5SourceBlock32RowsPart2Item0, Bool.true_and]

theorem case5SourceBlock32KeysPart2 :
    case5RowsForBlock32Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock32KeysPart2Item0 rfl)

theorem case5SourceBlock32Rows :
    case5RangeCheck case5ActualBlockRowsOK 32 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock32.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock32RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock32RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock32RowsPart0 p hp

theorem case5SourceBlock32Keys :
    case5RangeCheck case5ActualBlockKeysOK 32 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock32.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock32KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock32KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock32KeysPart0 p hp


theorem case5SourceBlock33Enum :
    case5RangeCheck case5RowBlockCheck 33 1 = true :=
  case5BoundedRows_check 33 (by decide +kernel)

private theorem case5SourceBlock33RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock33RowsPart0Item0 : case5RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock33KeysPart0Item0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock33RowsPart0Item1 : case5RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock33KeysPart0Item1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock33RowsPart0Item2 : case5RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock33KeysPart0Item2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock33RowsPart0Item3 : case5RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock33KeysPart0Item3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock33RowsPart0 : case5RowsForBlock33Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock33Part0, List.all_cons, List.all_nil, case5SourceBlock33RowsPart0Item0, case5SourceBlock33RowsPart0Item1, case5SourceBlock33RowsPart0Item2, case5SourceBlock33RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock33KeysPart0 :
    case5RowsForBlock33Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock33KeysPart0Item0 (case5BoolAndTrue case5SourceBlock33KeysPart0Item1 (case5BoolAndTrue case5SourceBlock33KeysPart0Item2 (case5BoolAndTrue case5SourceBlock33KeysPart0Item3 rfl))))

theorem case5SourceBlock33RowsPart1Item0 : case5RowOk ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock33KeysPart1Item0 : decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock33RowsPart1Item1 : case5RowOk ((33,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock33KeysPart1Item1 : decide (((33,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock33RowsPart1Item2 : case5RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock33KeysPart1Item2 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock33RowsPart1Item3 : case5RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock33KeysPart1Item3 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock33RowsPart1 : case5RowsForBlock33Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock33Part1, List.all_cons, List.all_nil, case5SourceBlock33RowsPart1Item0, case5SourceBlock33RowsPart1Item1, case5SourceBlock33RowsPart1Item2, case5SourceBlock33RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock33KeysPart1 :
    case5RowsForBlock33Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock33KeysPart1Item0 (case5BoolAndTrue case5SourceBlock33KeysPart1Item1 (case5BoolAndTrue case5SourceBlock33KeysPart1Item2 (case5BoolAndTrue case5SourceBlock33KeysPart1Item3 rfl))))

private theorem case5SourceBlock33RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry95.2) && ((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry96.2))) && ((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry100.2) && ((sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 33) case5BEntry113.2)))) = true := by decide +kernel

theorem case5SourceBlock33RowsPart2Item0 : case5RowOk ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).1).1)
theorem case5SourceBlock33KeysPart2Item0 : decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock33RowsPart2Item1 : case5RowOk ((33,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock33KeysPart2Item1 : decide (((33,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock33RowsPart2Item2 : case5RowOk ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock33KeysPart2Item2 : decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock33RowsPart2Item3 : case5RowOk ((33,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).2).1)
theorem case5SourceBlock33KeysPart2Item3 : decide (((33,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock33RowsPart2 : case5RowsForBlock33Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock33Part2, List.all_cons, List.all_nil, case5SourceBlock33RowsPart2Item0, case5SourceBlock33RowsPart2Item1, case5SourceBlock33RowsPart2Item2, case5SourceBlock33RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock33KeysPart2 :
    case5RowsForBlock33Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock33KeysPart2Item0 (case5BoolAndTrue case5SourceBlock33KeysPart2Item1 (case5BoolAndTrue case5SourceBlock33KeysPart2Item2 (case5BoolAndTrue case5SourceBlock33KeysPart2Item3 rfl))))

theorem case5SourceBlock33RowsPart3Item0 : case5RowOk ((33,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock33KeysPart3Item0 : decide (((33,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock33RowsPart3Item1 : case5RowOk ((33,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((33,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock33RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock33KeysPart3Item1 : decide (((33,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((33,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock33RowsPart3 : case5RowsForBlock33Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock33Part3, List.all_cons, List.all_nil, case5SourceBlock33RowsPart3Item0, case5SourceBlock33RowsPart3Item1, Bool.true_and]

theorem case5SourceBlock33KeysPart3 :
    case5RowsForBlock33Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((33,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock33KeysPart3Item0 (case5BoolAndTrue case5SourceBlock33KeysPart3Item1 rfl))

theorem case5SourceBlock33Rows :
    case5RangeCheck case5ActualBlockRowsOK 33 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock33.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock33RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock33RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock33RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock33RowsPart0 p hp

theorem case5SourceBlock33Keys :
    case5RangeCheck case5ActualBlockKeysOK 33 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock33.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock33KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock33KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock33KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock33KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
