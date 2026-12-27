module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock12Enum :
    case5RangeCheck case5RowBlockCheck 12 1 = true :=
  case5BoundedRows_check 12 (by decide +kernel)

private theorem case5SourceBlock12RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock12RowsPart0Item0 : case5RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock12KeysPart0Item0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock12RowsPart0Item1 : case5RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock12KeysPart0Item1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock12RowsPart0Item2 : case5RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock12KeysPart0Item2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock12RowsPart0Item3 : case5RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock12KeysPart0Item3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock12RowsPart0 : case5RowsForBlock12Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part0, List.all_cons, List.all_nil, case5SourceBlock12RowsPart0Item0, case5SourceBlock12RowsPart0Item1, case5SourceBlock12RowsPart0Item2, case5SourceBlock12RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart0 :
    case5RowsForBlock12Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart0Item0 (case5BoolAndTrue case5SourceBlock12KeysPart0Item1 (case5BoolAndTrue case5SourceBlock12KeysPart0Item2 (case5BoolAndTrue case5SourceBlock12KeysPart0Item3 rfl))))

theorem case5SourceBlock12RowsPart1Item0 : case5RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock12KeysPart1Item0 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock12RowsPart1Item1 : case5RowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock12KeysPart1Item1 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock12RowsPart1Item2 : case5RowOk ((12,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock12KeysPart1Item2 : decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock12RowsPart1Item3 : case5RowOk ((12,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock12KeysPart1Item3 : decide (((12,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock12RowsPart1 : case5RowsForBlock12Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part1, List.all_cons, List.all_nil, case5SourceBlock12RowsPart1Item0, case5SourceBlock12RowsPart1Item1, case5SourceBlock12RowsPart1Item2, case5SourceBlock12RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart1 :
    case5RowsForBlock12Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart1Item0 (case5BoolAndTrue case5SourceBlock12KeysPart1Item1 (case5BoolAndTrue case5SourceBlock12KeysPart1Item2 (case5BoolAndTrue case5SourceBlock12KeysPart1Item3 rfl))))

private theorem case5SourceBlock12RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry116.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry95.2))) && (((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry99.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry103.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry109.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry117.2)))) = true := by decide +kernel

theorem case5SourceBlock12RowsPart2Item0 : case5RowOk ((12,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock12KeysPart2Item0 : decide (((12,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116 (by decide))

theorem case5SourceBlock12RowsPart2Item1 : case5RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock12KeysPart2Item1 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock12RowsPart2Item2 : case5RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock12KeysPart2Item2 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock12RowsPart2Item3 : case5RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock12KeysPart2Item3 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock12RowsPart2 : case5RowsForBlock12Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part2, List.all_cons, List.all_nil, case5SourceBlock12RowsPart2Item0, case5SourceBlock12RowsPart2Item1, case5SourceBlock12RowsPart2Item2, case5SourceBlock12RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart2 :
    case5RowsForBlock12Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart2Item0 (case5BoolAndTrue case5SourceBlock12KeysPart2Item1 (case5BoolAndTrue case5SourceBlock12KeysPart2Item2 (case5BoolAndTrue case5SourceBlock12KeysPart2Item3 rfl))))

theorem case5SourceBlock12RowsPart3Item0 : case5RowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock12KeysPart3Item0 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock12RowsPart3Item1 : case5RowOk ((12,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock12KeysPart3Item1 : decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock12RowsPart3Item2 : case5RowOk ((12,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock12KeysPart3Item2 : decide (((12,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock12RowsPart3Item3 : case5RowOk ((12,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock12KeysPart3Item3 : decide (((12,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117 (by decide))

theorem case5SourceBlock12RowsPart3 : case5RowsForBlock12Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part3, List.all_cons, List.all_nil, case5SourceBlock12RowsPart3Item0, case5SourceBlock12RowsPart3Item1, case5SourceBlock12RowsPart3Item2, case5SourceBlock12RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart3 :
    case5RowsForBlock12Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart3Item0 (case5BoolAndTrue case5SourceBlock12KeysPart3Item1 (case5BoolAndTrue case5SourceBlock12KeysPart3Item2 (case5BoolAndTrue case5SourceBlock12KeysPart3Item3 rfl))))

private theorem case5SourceBlock12RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry100.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry110.2))) && (((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry118.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry105.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry111.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry119.2)))) = true := by decide +kernel

theorem case5SourceBlock12RowsPart4Item0 : case5RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock12KeysPart4Item0 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock12RowsPart4Item1 : case5RowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock12KeysPart4Item1 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock12RowsPart4Item2 : case5RowOk ((12,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock12KeysPart4Item2 : decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock12RowsPart4Item3 : case5RowOk ((12,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock12KeysPart4Item3 : decide (((12,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock12RowsPart4 : case5RowsForBlock12Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part4, List.all_cons, List.all_nil, case5SourceBlock12RowsPart4Item0, case5SourceBlock12RowsPart4Item1, case5SourceBlock12RowsPart4Item2, case5SourceBlock12RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart4 :
    case5RowsForBlock12Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart4Item0 (case5BoolAndTrue case5SourceBlock12KeysPart4Item1 (case5BoolAndTrue case5SourceBlock12KeysPart4Item2 (case5BoolAndTrue case5SourceBlock12KeysPart4Item3 rfl))))

theorem case5SourceBlock12RowsPart5Item0 : case5RowOk ((12,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock12KeysPart5Item0 : decide (((12,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118 (by decide))

theorem case5SourceBlock12RowsPart5Item1 : case5RowOk ((12,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock12KeysPart5Item1 : decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock12RowsPart5Item2 : case5RowOk ((12,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock12KeysPart5Item2 : decide (((12,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock12RowsPart5Item3 : case5RowOk ((12,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock12KeysPart5Item3 : decide (((12,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119 (by decide))

theorem case5SourceBlock12RowsPart5 : case5RowsForBlock12Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part5, List.all_cons, List.all_nil, case5SourceBlock12RowsPart5Item0, case5SourceBlock12RowsPart5Item1, case5SourceBlock12RowsPart5Item2, case5SourceBlock12RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart5 :
    case5RowsForBlock12Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart5Item0 (case5BoolAndTrue case5SourceBlock12KeysPart5Item1 (case5BoolAndTrue case5SourceBlock12KeysPart5Item2 (case5BoolAndTrue case5SourceBlock12KeysPart5Item3 rfl))))

private theorem case5SourceBlock12RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry120.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry112.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry113.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry121.2))) && (((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry122.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry134.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry123.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry124.2)))) = true := by decide +kernel

theorem case5SourceBlock12RowsPart6Item0 : case5RowOk ((12,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock12KeysPart6Item0 : decide (((12,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120 (by decide))

theorem case5SourceBlock12RowsPart6Item1 : case5RowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock12KeysPart6Item1 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock12RowsPart6Item2 : case5RowOk ((12,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock12KeysPart6Item2 : decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock12RowsPart6Item3 : case5RowOk ((12,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock12KeysPart6Item3 : decide (((12,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock12RowsPart6 : case5RowsForBlock12Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part6, List.all_cons, List.all_nil, case5SourceBlock12RowsPart6Item0, case5SourceBlock12RowsPart6Item1, case5SourceBlock12RowsPart6Item2, case5SourceBlock12RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart6 :
    case5RowsForBlock12Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart6Item0 (case5BoolAndTrue case5SourceBlock12KeysPart6Item1 (case5BoolAndTrue case5SourceBlock12KeysPart6Item2 (case5BoolAndTrue case5SourceBlock12KeysPart6Item3 rfl))))

theorem case5SourceBlock12RowsPart7Item0 : case5RowOk ((12,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock12KeysPart7Item0 : decide (((12,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock12RowsPart7Item1 : case5RowOk ((12,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock12KeysPart7Item1 : decide (((12,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134 (by decide))

theorem case5SourceBlock12RowsPart7Item2 : case5RowOk ((12,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock12KeysPart7Item2 : decide (((12,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock12RowsPart7Item3 : case5RowOk ((12,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock12KeysPart7Item3 : decide (((12,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock12RowsPart7 : case5RowsForBlock12Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part7, List.all_cons, List.all_nil, case5SourceBlock12RowsPart7Item0, case5SourceBlock12RowsPart7Item1, case5SourceBlock12RowsPart7Item2, case5SourceBlock12RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart7 :
    case5RowsForBlock12Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart7Item0 (case5BoolAndTrue case5SourceBlock12KeysPart7Item1 (case5BoolAndTrue case5SourceBlock12KeysPart7Item2 (case5BoolAndTrue case5SourceBlock12KeysPart7Item3 rfl))))

private theorem case5SourceBlock12RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry136.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry138.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry140.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry97.2))) && (((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry101.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry106.2)) && ((sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry114.2) && (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry107.2)))) = true := by decide +kernel

theorem case5SourceBlock12RowsPart8Item0 : case5RowOk ((12,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock12KeysPart8Item0 : decide (((12,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136 (by decide))

theorem case5SourceBlock12RowsPart8Item1 : case5RowOk ((12,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock12KeysPart8Item1 : decide (((12,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138 (by decide))

theorem case5SourceBlock12RowsPart8Item2 : case5RowOk ((12,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock12KeysPart8Item2 : decide (((12,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock12RowsPart8Item3 : case5RowOk ((12,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock12KeysPart8Item3 : decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock12RowsPart8 : case5RowsForBlock12Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part8, List.all_cons, List.all_nil, case5SourceBlock12RowsPart8Item0, case5SourceBlock12RowsPart8Item1, case5SourceBlock12RowsPart8Item2, case5SourceBlock12RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart8 :
    case5RowsForBlock12Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart8Item0 (case5BoolAndTrue case5SourceBlock12KeysPart8Item1 (case5BoolAndTrue case5SourceBlock12KeysPart8Item2 (case5BoolAndTrue case5SourceBlock12KeysPart8Item3 rfl))))

theorem case5SourceBlock12RowsPart9Item0 : case5RowOk ((12,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock12KeysPart9Item0 : decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock12RowsPart9Item1 : case5RowOk ((12,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock12KeysPart9Item1 : decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock12RowsPart9Item2 : case5RowOk ((12,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock12KeysPart9Item2 : decide (((12,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114 (by decide))

theorem case5SourceBlock12RowsPart9Item3 : case5RowOk ((12,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock12RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock12KeysPart9Item3 : decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock12RowsPart9 : case5RowsForBlock12Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part9, List.all_cons, List.all_nil, case5SourceBlock12RowsPart9Item0, case5SourceBlock12RowsPart9Item1, case5SourceBlock12RowsPart9Item2, case5SourceBlock12RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock12KeysPart9 :
    case5RowsForBlock12Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart9Item0 (case5BoolAndTrue case5SourceBlock12KeysPart9Item1 (case5BoolAndTrue case5SourceBlock12KeysPart9Item2 (case5BoolAndTrue case5SourceBlock12KeysPart9Item3 rfl))))

private theorem case5SourceBlock12RowsPart10Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 12) case5BEntry115.2) = true := by decide +kernel

theorem case5SourceBlock12RowsPart10Item0 : case5RowOk ((12,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((12,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115
    (by decide) (sparseRow_zero case5SourceBlock12RowsPart10Item0_batch)
theorem case5SourceBlock12KeysPart10Item0 : decide (((12,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((12,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115 (by decide))

theorem case5SourceBlock12RowsPart10 : case5RowsForBlock12Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock12Part10, List.all_cons, List.all_nil, case5SourceBlock12RowsPart10Item0, Bool.true_and]

theorem case5SourceBlock12KeysPart10 :
    case5RowsForBlock12Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((12,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock12KeysPart10Item0 rfl)

theorem case5SourceBlock12Rows :
    case5RangeCheck case5ActualBlockRowsOK 12 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock12.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock12RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock12RowsPart0 p hp

theorem case5SourceBlock12Keys :
    case5RangeCheck case5ActualBlockKeysOK 12 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock12 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock12KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock12KeysPart0 p hp


theorem case5SourceBlock13Enum :
    case5RangeCheck case5RowBlockCheck 13 1 = true :=
  case5BoundedRows_check 13 (by decide +kernel)

private theorem case5SourceBlock13RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry98.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry102.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry108.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart0Item0 : case5RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart0Item0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock13RowsPart0Item1 : case5RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart0Item1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock13RowsPart0Item2 : case5RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart0Item2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock13RowsPart0Item3 : case5RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart0Item3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock13RowsPart0 : case5RowsForBlock13Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part0, List.all_cons, List.all_nil, case5SourceBlock13RowsPart0Item0, case5SourceBlock13RowsPart0Item1, case5SourceBlock13RowsPart0Item2, case5SourceBlock13RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart0 :
    case5RowsForBlock13Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart0Item0 (case5BoolAndTrue case5SourceBlock13KeysPart0Item1 (case5BoolAndTrue case5SourceBlock13KeysPart0Item2 (case5BoolAndTrue case5SourceBlock13KeysPart0Item3 rfl))))

theorem case5SourceBlock13RowsPart1Item0 : case5RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart1Item0 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock13RowsPart1Item1 : case5RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart1Item1 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry98 case5BEntryMem98 (by decide))

theorem case5SourceBlock13RowsPart1Item2 : case5RowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart1Item2 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry102 case5BEntryMem102 (by decide))

theorem case5SourceBlock13RowsPart1Item3 : case5RowOk ((13,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart1Item3 : decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry108 case5BEntryMem108 (by decide))

theorem case5SourceBlock13RowsPart1 : case5RowsForBlock13Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part1, List.all_cons, List.all_nil, case5SourceBlock13RowsPart1Item0, case5SourceBlock13RowsPart1Item1, case5SourceBlock13RowsPart1Item2, case5SourceBlock13RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart1 :
    case5RowsForBlock13Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart1Item0 (case5BoolAndTrue case5SourceBlock13KeysPart1Item1 (case5BoolAndTrue case5SourceBlock13KeysPart1Item2 (case5BoolAndTrue case5SourceBlock13KeysPart1Item3 rfl))))

private theorem case5SourceBlock13RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry116.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry129.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry94.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry95.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry99.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry103.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry109.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart2Item0 : case5RowOk ((13,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart2Item0 : decide (((13,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry116 case5BEntryMem116 (by decide))

theorem case5SourceBlock13RowsPart2Item1 : case5RowOk ((13,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry129 case5BEntryMem129
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart2Item1 : decide (((13,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry129 case5BEntryMem129 (by decide))

theorem case5SourceBlock13RowsPart2Item2 : case5RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart2Item2 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock13RowsPart2Item3 : case5RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart2Item3 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock13RowsPart2 : case5RowsForBlock13Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part2, List.all_cons, List.all_nil, case5SourceBlock13RowsPart2Item0, case5SourceBlock13RowsPart2Item1, case5SourceBlock13RowsPart2Item2, case5SourceBlock13RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart2 :
    case5RowsForBlock13Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart2Item0 (case5BoolAndTrue case5SourceBlock13KeysPart2Item1 (case5BoolAndTrue case5SourceBlock13KeysPart2Item2 (case5BoolAndTrue case5SourceBlock13KeysPart2Item3 rfl))))

theorem case5SourceBlock13RowsPart3Item0 : case5RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart3Item0 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock13RowsPart3Item1 : case5RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart3Item1 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry99 case5BEntryMem99 (by decide))

theorem case5SourceBlock13RowsPart3Item2 : case5RowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart3Item2 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry103 case5BEntryMem103 (by decide))

theorem case5SourceBlock13RowsPart3Item3 : case5RowOk ((13,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart3Item3 : decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry109 case5BEntryMem109 (by decide))

theorem case5SourceBlock13RowsPart3 : case5RowsForBlock13Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part3, List.all_cons, List.all_nil, case5SourceBlock13RowsPart3Item0, case5SourceBlock13RowsPart3Item1, case5SourceBlock13RowsPart3Item2, case5SourceBlock13RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart3 :
    case5RowsForBlock13Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart3Item0 (case5BoolAndTrue case5SourceBlock13KeysPart3Item1 (case5BoolAndTrue case5SourceBlock13KeysPart3Item2 (case5BoolAndTrue case5SourceBlock13KeysPart3Item3 rfl))))

private theorem case5SourceBlock13RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry117.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry130.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry96.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry100.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry104.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry110.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry118.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry131.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart4Item0 : case5RowOk ((13,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart4Item0 : decide (((13,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry117 case5BEntryMem117 (by decide))

theorem case5SourceBlock13RowsPart4Item1 : case5RowOk ((13,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry130 case5BEntryMem130
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart4Item1 : decide (((13,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry130 case5BEntryMem130 (by decide))

theorem case5SourceBlock13RowsPart4Item2 : case5RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart4Item2 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock13RowsPart4Item3 : case5RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart4Item3 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry100 case5BEntryMem100 (by decide))

theorem case5SourceBlock13RowsPart4 : case5RowsForBlock13Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part4, List.all_cons, List.all_nil, case5SourceBlock13RowsPart4Item0, case5SourceBlock13RowsPart4Item1, case5SourceBlock13RowsPart4Item2, case5SourceBlock13RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart4 :
    case5RowsForBlock13Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart4Item0 (case5BoolAndTrue case5SourceBlock13KeysPart4Item1 (case5BoolAndTrue case5SourceBlock13KeysPart4Item2 (case5BoolAndTrue case5SourceBlock13KeysPart4Item3 rfl))))

theorem case5SourceBlock13RowsPart5Item0 : case5RowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart5Item0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry104 case5BEntryMem104 (by decide))

theorem case5SourceBlock13RowsPart5Item1 : case5RowOk ((13,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart5Item1 : decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry110 case5BEntryMem110 (by decide))

theorem case5SourceBlock13RowsPart5Item2 : case5RowOk ((13,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart5Item2 : decide (((13,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry118 case5BEntryMem118 (by decide))

theorem case5SourceBlock13RowsPart5Item3 : case5RowOk ((13,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry131 case5BEntryMem131
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart5Item3 : decide (((13,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry131 case5BEntryMem131 (by decide))

theorem case5SourceBlock13RowsPart5 : case5RowsForBlock13Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part5, List.all_cons, List.all_nil, case5SourceBlock13RowsPart5Item0, case5SourceBlock13RowsPart5Item1, case5SourceBlock13RowsPart5Item2, case5SourceBlock13RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart5 :
    case5RowsForBlock13Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart5Item0 (case5BoolAndTrue case5SourceBlock13KeysPart5Item1 (case5BoolAndTrue case5SourceBlock13KeysPart5Item2 (case5BoolAndTrue case5SourceBlock13KeysPart5Item3 rfl))))

private theorem case5SourceBlock13RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry105.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry111.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry119.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry132.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry120.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry133.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry113.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart6Item0 : case5RowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart6Item0 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry105 case5BEntryMem105 (by decide))

theorem case5SourceBlock13RowsPart6Item1 : case5RowOk ((13,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart6Item1 : decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry111 case5BEntryMem111 (by decide))

theorem case5SourceBlock13RowsPart6Item2 : case5RowOk ((13,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart6Item2 : decide (((13,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry119 case5BEntryMem119 (by decide))

theorem case5SourceBlock13RowsPart6Item3 : case5RowOk ((13,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry132 case5BEntryMem132
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart6Item3 : decide (((13,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry132 case5BEntryMem132 (by decide))

theorem case5SourceBlock13RowsPart6 : case5RowsForBlock13Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part6, List.all_cons, List.all_nil, case5SourceBlock13RowsPart6Item0, case5SourceBlock13RowsPart6Item1, case5SourceBlock13RowsPart6Item2, case5SourceBlock13RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart6 :
    case5RowsForBlock13Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart6Item0 (case5BoolAndTrue case5SourceBlock13KeysPart6Item1 (case5BoolAndTrue case5SourceBlock13KeysPart6Item2 (case5BoolAndTrue case5SourceBlock13KeysPart6Item3 rfl))))

theorem case5SourceBlock13RowsPart7Item0 : case5RowOk ((13,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart7Item0 : decide (((13,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry120 case5BEntryMem120 (by decide))

theorem case5SourceBlock13RowsPart7Item1 : case5RowOk ((13,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry133 case5BEntryMem133
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart7Item1 : decide (((13,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry133 case5BEntryMem133 (by decide))

theorem case5SourceBlock13RowsPart7Item2 : case5RowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart7Item2 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock13RowsPart7Item3 : case5RowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart7Item3 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock13RowsPart7 : case5RowsForBlock13Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part7, List.all_cons, List.all_nil, case5SourceBlock13RowsPart7Item0, case5SourceBlock13RowsPart7Item1, case5SourceBlock13RowsPart7Item2, case5SourceBlock13RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart7 :
    case5RowsForBlock13Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart7Item0 (case5BoolAndTrue case5SourceBlock13KeysPart7Item1 (case5BoolAndTrue case5SourceBlock13KeysPart7Item2 (case5BoolAndTrue case5SourceBlock13KeysPart7Item3 rfl))))

private theorem case5SourceBlock13RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry121.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry122.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry134.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry135.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry152.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry123.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry124.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry136.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart8Item0 : case5RowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart8Item0 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry121 case5BEntryMem121 (by decide))

theorem case5SourceBlock13RowsPart8Item1 : case5RowOk ((13,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart8Item1 : decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry122 case5BEntryMem122 (by decide))

theorem case5SourceBlock13RowsPart8Item2 : case5RowOk ((13,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart8Item2 : decide (((13,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry134 case5BEntryMem134 (by decide))

theorem case5SourceBlock13RowsPart8Item3 : case5RowOk ((13,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart8Item3 : decide (((13,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry135 case5BEntryMem135 (by decide))

theorem case5SourceBlock13RowsPart8 : case5RowsForBlock13Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part8, List.all_cons, List.all_nil, case5SourceBlock13RowsPart8Item0, case5SourceBlock13RowsPart8Item1, case5SourceBlock13RowsPart8Item2, case5SourceBlock13RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart8 :
    case5RowsForBlock13Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart8Item0 (case5BoolAndTrue case5SourceBlock13KeysPart8Item1 (case5BoolAndTrue case5SourceBlock13KeysPart8Item2 (case5BoolAndTrue case5SourceBlock13KeysPart8Item3 rfl))))

theorem case5SourceBlock13RowsPart9Item0 : case5RowOk ((13,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry152 case5BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart9Item0 : decide (((13,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry152 case5BEntryMem152 (by decide))

theorem case5SourceBlock13RowsPart9Item1 : case5RowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart9Item1 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry123 case5BEntryMem123 (by decide))

theorem case5SourceBlock13RowsPart9Item2 : case5RowOk ((13,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart9Item2 : decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry124 case5BEntryMem124 (by decide))

theorem case5SourceBlock13RowsPart9Item3 : case5RowOk ((13,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart9Item3 : decide (((13,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry136 case5BEntryMem136 (by decide))

theorem case5SourceBlock13RowsPart9 : case5RowsForBlock13Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part9, List.all_cons, List.all_nil, case5SourceBlock13RowsPart9Item0, case5SourceBlock13RowsPart9Item1, case5SourceBlock13RowsPart9Item2, case5SourceBlock13RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart9 :
    case5RowsForBlock13Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart9Item0 (case5BoolAndTrue case5SourceBlock13KeysPart9Item1 (case5BoolAndTrue case5SourceBlock13KeysPart9Item2 (case5BoolAndTrue case5SourceBlock13KeysPart9Item3 rfl))))

private theorem case5SourceBlock13RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry137.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry154.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry138.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry139.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry156.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry158.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry140.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry141.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart10Item0 : case5RowOk ((13,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart10Item0 : decide (((13,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry137 case5BEntryMem137 (by decide))

theorem case5SourceBlock13RowsPart10Item1 : case5RowOk ((13,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry154 case5BEntryMem154
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart10Item1 : decide (((13,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry154 case5BEntryMem154 (by decide))

theorem case5SourceBlock13RowsPart10Item2 : case5RowOk ((13,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart10Item2 : decide (((13,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry138 case5BEntryMem138 (by decide))

theorem case5SourceBlock13RowsPart10Item3 : case5RowOk ((13,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart10Item3 : decide (((13,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry139 case5BEntryMem139 (by decide))

theorem case5SourceBlock13RowsPart10 : case5RowsForBlock13Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part10, List.all_cons, List.all_nil, case5SourceBlock13RowsPart10Item0, case5SourceBlock13RowsPart10Item1, case5SourceBlock13RowsPart10Item2, case5SourceBlock13RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart10 :
    case5RowsForBlock13Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart10Item0 (case5BoolAndTrue case5SourceBlock13KeysPart10Item1 (case5BoolAndTrue case5SourceBlock13KeysPart10Item2 (case5BoolAndTrue case5SourceBlock13KeysPart10Item3 rfl))))

theorem case5SourceBlock13RowsPart11Item0 : case5RowOk ((13,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry156 case5BEntryMem156
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart11Item0 : decide (((13,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry156 case5BEntryMem156 (by decide))

theorem case5SourceBlock13RowsPart11Item1 : case5RowOk ((13,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry158 case5BEntryMem158
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart11Item1 : decide (((13,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry158 case5BEntryMem158 (by decide))

theorem case5SourceBlock13RowsPart11Item2 : case5RowOk ((13,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart11Item2 : decide (((13,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry140 case5BEntryMem140 (by decide))

theorem case5SourceBlock13RowsPart11Item3 : case5RowOk ((13,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart11Item3 : decide (((13,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry141 case5BEntryMem141 (by decide))

theorem case5SourceBlock13RowsPart11 : case5RowsForBlock13Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part11, List.all_cons, List.all_nil, case5SourceBlock13RowsPart11Item0, case5SourceBlock13RowsPart11Item1, case5SourceBlock13RowsPart11Item2, case5SourceBlock13RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart11 :
    case5RowsForBlock13Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart11Item0 (case5BoolAndTrue case5SourceBlock13KeysPart11Item1 (case5BoolAndTrue case5SourceBlock13KeysPart11Item2 (case5BoolAndTrue case5SourceBlock13KeysPart11Item3 rfl))))

private theorem case5SourceBlock13RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry160.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry161.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry163.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry164.2))) && (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry167.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry97.2)) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry101.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry106.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart12Item0 : case5RowOk ((13,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock13KeysPart12Item0 : decide (((13,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry160 case5BEntryMem160 (by decide))

theorem case5SourceBlock13RowsPart12Item1 : case5RowOk ((13,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry161 case5BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock13KeysPart12Item1 : decide (((13,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry161 case5BEntryMem161 (by decide))

theorem case5SourceBlock13RowsPart12Item2 : case5RowOk ((13,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart12Item2 : decide (((13,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry163 case5BEntryMem163 (by decide))

theorem case5SourceBlock13RowsPart12Item3 : case5RowOk ((13,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry164 case5BEntryMem164
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart12Item3 : decide (((13,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry164 case5BEntryMem164 (by decide))

theorem case5SourceBlock13RowsPart12 : case5RowsForBlock13Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part12, List.all_cons, List.all_nil, case5SourceBlock13RowsPart12Item0, case5SourceBlock13RowsPart12Item1, case5SourceBlock13RowsPart12Item2, case5SourceBlock13RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart12 :
    case5RowsForBlock13Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart12Item0 (case5BoolAndTrue case5SourceBlock13KeysPart12Item1 (case5BoolAndTrue case5SourceBlock13KeysPart12Item2 (case5BoolAndTrue case5SourceBlock13KeysPart12Item3 rfl))))

theorem case5SourceBlock13RowsPart13Item0 : case5RowOk ((13,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry167 case5BEntryMem167
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock13KeysPart13Item0 : decide (((13,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry167 case5BEntryMem167 (by decide))

theorem case5SourceBlock13RowsPart13Item1 : case5RowOk ((13,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock13KeysPart13Item1 : decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry97 case5BEntryMem97 (by decide))

theorem case5SourceBlock13RowsPart13Item2 : case5RowOk ((13,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart13Item2 : decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry101 case5BEntryMem101 (by decide))

theorem case5SourceBlock13RowsPart13Item3 : case5RowOk ((13,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart13Item3 : decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry106 case5BEntryMem106 (by decide))

theorem case5SourceBlock13RowsPart13 : case5RowsForBlock13Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part13, List.all_cons, List.all_nil, case5SourceBlock13RowsPart13Item0, case5SourceBlock13RowsPart13Item1, case5SourceBlock13RowsPart13Item2, case5SourceBlock13RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart13 :
    case5RowsForBlock13Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart13Item0 (case5BoolAndTrue case5SourceBlock13KeysPart13Item1 (case5BoolAndTrue case5SourceBlock13KeysPart13Item2 (case5BoolAndTrue case5SourceBlock13KeysPart13Item3 rfl))))

private theorem case5SourceBlock13RowsPart14Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry114.2) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry125.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry107.2))) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry115.2) && ((sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry126.2) && (sparseRow (case5LookupBlock case5BlockCache 13) case5BEntry127.2)))) = true := by decide +kernel

theorem case5SourceBlock13RowsPart14Item0 : case5RowOk ((13,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).1).1)
theorem case5SourceBlock13KeysPart14Item0 : decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry114 case5BEntryMem114 (by decide))

theorem case5SourceBlock13RowsPart14Item1 : case5RowOk ((13,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock13KeysPart14Item1 : decide (((13,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry125 case5BEntryMem125 (by decide))

theorem case5SourceBlock13RowsPart14Item2 : case5RowOk ((13,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock13KeysPart14Item2 : decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry107 case5BEntryMem107 (by decide))

theorem case5SourceBlock13RowsPart14Item3 : case5RowOk ((13,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).2).1)
theorem case5SourceBlock13KeysPart14Item3 : decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry115 case5BEntryMem115 (by decide))

theorem case5SourceBlock13RowsPart14 : case5RowsForBlock13Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part14, List.all_cons, List.all_nil, case5SourceBlock13RowsPart14Item0, case5SourceBlock13RowsPart14Item1, case5SourceBlock13RowsPart14Item2, case5SourceBlock13RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock13KeysPart14 :
    case5RowsForBlock13Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart14Item0 (case5BoolAndTrue case5SourceBlock13KeysPart14Item1 (case5BoolAndTrue case5SourceBlock13KeysPart14Item2 (case5BoolAndTrue case5SourceBlock13KeysPart14Item3 rfl))))

theorem case5SourceBlock13RowsPart15Item0 : case5RowOk ((13,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock13KeysPart15Item0 : decide (((13,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry126 case5BEntryMem126 (by decide))

theorem case5SourceBlock13RowsPart15Item1 : case5RowOk ((13,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((13,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock13RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock13KeysPart15Item1 : decide (((13,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((13,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry127 case5BEntryMem127 (by decide))

theorem case5SourceBlock13RowsPart15 : case5RowsForBlock13Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock13Part15, List.all_cons, List.all_nil, case5SourceBlock13RowsPart15Item0, case5SourceBlock13RowsPart15Item1, Bool.true_and]

theorem case5SourceBlock13KeysPart15 :
    case5RowsForBlock13Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((13,⟨1,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((13,⟨1,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock13KeysPart15Item0 (case5BoolAndTrue case5SourceBlock13KeysPart15Item1 rfl))

theorem case5SourceBlock13Rows :
    case5RangeCheck case5ActualBlockRowsOK 13 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock13.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock13RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock13RowsPart0 p hp

theorem case5SourceBlock13Keys :
    case5RangeCheck case5ActualBlockKeysOK 13 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock13 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock13KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock13KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
