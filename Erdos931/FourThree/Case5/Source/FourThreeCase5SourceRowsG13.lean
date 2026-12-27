module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock47Enum :
    case5RangeCheck case5RowBlockCheck 47 1 = true :=
  case5BoundedRows_check 47 (by decide +kernel)

private theorem case5SourceBlock47RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry88.2) && ((sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry90.2))) && ((sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry91.2) && ((sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry93.2) && (sparseRow (case5LookupBlock case5BlockCache 47) case5BEntry94.2)))) = true := by decide +kernel

theorem case5SourceBlock47RowsPart0Item0 : case5RowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).1).1)
theorem case5SourceBlock47KeysPart0Item0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock47RowsPart0Item1 : case5RowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock47KeysPart0Item1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock47RowsPart0Item2 : case5RowOk ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock47KeysPart0Item2 : decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock47RowsPart0Item3 : case5RowOk ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).2).1)
theorem case5SourceBlock47KeysPart0Item3 : decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock47RowsPart0 : case5RowsForBlock47Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock47Part0, List.all_cons, List.all_nil, case5SourceBlock47RowsPart0Item0, case5SourceBlock47RowsPart0Item1, case5SourceBlock47RowsPart0Item2, case5SourceBlock47RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock47KeysPart0 :
    case5RowsForBlock47Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock47KeysPart0Item0 (case5BoolAndTrue case5SourceBlock47KeysPart0Item1 (case5BoolAndTrue case5SourceBlock47KeysPart0Item2 (case5BoolAndTrue case5SourceBlock47KeysPart0Item3 rfl))))

theorem case5SourceBlock47RowsPart1Item0 : case5RowOk ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock47KeysPart1Item0 : decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock47RowsPart1Item1 : case5RowOk ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock47RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock47KeysPart1Item1 : decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock47RowsPart1 : case5RowsForBlock47Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock47Part1, List.all_cons, List.all_nil, case5SourceBlock47RowsPart1Item0, case5SourceBlock47RowsPart1Item1, Bool.true_and]

theorem case5SourceBlock47KeysPart1 :
    case5RowsForBlock47Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock47KeysPart1Item0 (case5BoolAndTrue case5SourceBlock47KeysPart1Item1 rfl))

theorem case5SourceBlock47Rows :
    case5RangeCheck case5ActualBlockRowsOK 47 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock47.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock47RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock47RowsPart0 p hp

theorem case5SourceBlock47Keys :
    case5RangeCheck case5ActualBlockKeysOK 47 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock47.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock47KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock47KeysPart0 p hp


theorem case5SourceBlock48Enum :
    case5RangeCheck case5RowBlockCheck 48 1 = true :=
  case5BoundedRows_check 48 (by decide +kernel)

private theorem case5SourceBlock48RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry91.2))) && (((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry92.2) && (sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry95.2)))) = true := by decide +kernel

theorem case5SourceBlock48RowsPart0Item0 : case5RowOk ((48,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock48KeysPart0Item0 : decide (((48,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock48RowsPart0Item1 : case5RowOk ((48,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock48KeysPart0Item1 : decide (((48,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock48RowsPart0Item2 : case5RowOk ((48,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock48KeysPart0Item2 : decide (((48,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock48RowsPart0Item3 : case5RowOk ((48,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock48KeysPart0Item3 : decide (((48,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock48RowsPart0 : case5RowsForBlock48Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock48Part0, List.all_cons, List.all_nil, case5SourceBlock48RowsPart0Item0, case5SourceBlock48RowsPart0Item1, case5SourceBlock48RowsPart0Item2, case5SourceBlock48RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock48KeysPart0 :
    case5RowsForBlock48Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((48,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock48KeysPart0Item0 (case5BoolAndTrue case5SourceBlock48KeysPart0Item1 (case5BoolAndTrue case5SourceBlock48KeysPart0Item2 (case5BoolAndTrue case5SourceBlock48KeysPart0Item3 rfl))))

theorem case5SourceBlock48RowsPart1Item0 : case5RowOk ((48,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock48KeysPart1Item0 : decide (((48,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry92 case5BEntryMem92 (by decide))

theorem case5SourceBlock48RowsPart1Item1 : case5RowOk ((48,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock48KeysPart1Item1 : decide (((48,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock48RowsPart1Item2 : case5RowOk ((48,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock48KeysPart1Item2 : decide (((48,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock48RowsPart1Item3 : case5RowOk ((48,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock48KeysPart1Item3 : decide (((48,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry95 case5BEntryMem95 (by decide))

theorem case5SourceBlock48RowsPart1 : case5RowsForBlock48Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock48Part1, List.all_cons, List.all_nil, case5SourceBlock48RowsPart1Item0, case5SourceBlock48RowsPart1Item1, case5SourceBlock48RowsPart1Item2, case5SourceBlock48RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock48KeysPart1 :
    case5RowsForBlock48Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((48,⟨1,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock48KeysPart1Item0 (case5BoolAndTrue case5SourceBlock48KeysPart1Item1 (case5BoolAndTrue case5SourceBlock48KeysPart1Item2 (case5BoolAndTrue case5SourceBlock48KeysPart1Item3 rfl))))

private theorem case5SourceBlock48RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry96.2) && ((sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry112.2) && (sparseRow (case5LookupBlock case5BlockCache 48) case5BEntry113.2))) = true := by decide +kernel

theorem case5SourceBlock48RowsPart2Item0 : case5RowOk ((48,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock48RowsPart2Item0_batch).1)
theorem case5SourceBlock48KeysPart2Item0 : decide (((48,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry96 case5BEntryMem96 (by decide))

theorem case5SourceBlock48RowsPart2Item1 : case5RowOk ((48,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart2Item0_batch).2).1)
theorem case5SourceBlock48KeysPart2Item1 : decide (((48,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock48RowsPart2Item2 : case5RowOk ((48,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((48,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock48RowsPart2Item0_batch).2).2)
theorem case5SourceBlock48KeysPart2Item2 : decide (((48,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((48,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry113 case5BEntryMem113 (by decide))

theorem case5SourceBlock48RowsPart2 : case5RowsForBlock48Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock48Part2, List.all_cons, List.all_nil, case5SourceBlock48RowsPart2Item0, case5SourceBlock48RowsPart2Item1, case5SourceBlock48RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock48KeysPart2 :
    case5RowsForBlock48Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((48,⟨1,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((48,⟨1,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock48KeysPart2Item0 (case5BoolAndTrue case5SourceBlock48KeysPart2Item1 (case5BoolAndTrue case5SourceBlock48KeysPart2Item2 rfl)))

theorem case5SourceBlock48Rows :
    case5RangeCheck case5ActualBlockRowsOK 48 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock48.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock48 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock48RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock48RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock48RowsPart0 p hp

theorem case5SourceBlock48Keys :
    case5RangeCheck case5ActualBlockKeysOK 48 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock48.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock48 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock48KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock48KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock48KeysPart0 p hp


theorem case5SourceBlock49Enum :
    case5RangeCheck case5RowBlockCheck 49 1 = true :=
  case5BoundedRows_check 49 (by decide +kernel)

private theorem case5SourceBlock49RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry0.2) && ((sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry1.2) && (sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry2.2))) && (((sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry3.2) && (sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry11.2)) && ((sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry12.2) && (sparseRow (case5LookupBlock case5BlockCache 49) case5BEntry36.2)))) = true := by decide +kernel

theorem case5SourceBlock49RowsPart0Item0 : case5RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).1).1)
theorem case5SourceBlock49KeysPart0Item0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock49RowsPart0Item1 : case5RowOk ((49,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock49KeysPart0Item1 : decide (((49,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock49RowsPart0Item2 : case5RowOk ((49,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock49KeysPart0Item2 : decide (((49,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock49RowsPart0Item3 : case5RowOk ((49,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock49KeysPart0Item3 : decide (((49,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry3 case5BEntryMem3 (by decide))

theorem case5SourceBlock49RowsPart0 : case5RowsForBlock49Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock49Part0, List.all_cons, List.all_nil, case5SourceBlock49RowsPart0Item0, case5SourceBlock49RowsPart0Item1, case5SourceBlock49RowsPart0Item2, case5SourceBlock49RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock49KeysPart0 :
    case5RowsForBlock49Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((49,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((49,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((49,⟨1,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock49KeysPart0Item0 (case5BoolAndTrue case5SourceBlock49KeysPart0Item1 (case5BoolAndTrue case5SourceBlock49KeysPart0Item2 (case5BoolAndTrue case5SourceBlock49KeysPart0Item3 rfl))))

theorem case5SourceBlock49RowsPart1Item0 : case5RowOk ((49,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock49KeysPart1Item0 : decide (((49,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock49RowsPart1Item1 : case5RowOk ((49,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock49KeysPart1Item1 : decide (((49,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry12 case5BEntryMem12 (by decide))

theorem case5SourceBlock49RowsPart1Item2 : case5RowOk ((49,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((49,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock49RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock49KeysPart1Item2 : decide (((49,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((49,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry36 case5BEntryMem36 (by decide))

theorem case5SourceBlock49RowsPart1 : case5RowsForBlock49Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock49Part1, List.all_cons, List.all_nil, case5SourceBlock49RowsPart1Item0, case5SourceBlock49RowsPart1Item1, case5SourceBlock49RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock49KeysPart1 :
    case5RowsForBlock49Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((49,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((49,⟨1,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((49,⟨1,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock49KeysPart1Item0 (case5BoolAndTrue case5SourceBlock49KeysPart1Item1 (case5BoolAndTrue case5SourceBlock49KeysPart1Item2 rfl)))

theorem case5SourceBlock49Rows :
    case5RangeCheck case5ActualBlockRowsOK 49 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock49.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock49 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock49RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock49RowsPart0 p hp

theorem case5SourceBlock49Keys :
    case5RangeCheck case5ActualBlockKeysOK 49 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock49.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock49 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock49KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock49KeysPart0 p hp


theorem case5SourceBlock50Enum :
    case5RangeCheck case5RowBlockCheck 50 1 = true :=
  case5BoundedRows_check 50 (by decide +kernel)

private theorem case5SourceBlock50RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 50) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 50) case5BEntry1.2)) = true := by decide +kernel

theorem case5SourceBlock50RowsPart0Item0 : case5RowOk ((50,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((50,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock50RowsPart0Item0_batch).1)
theorem case5SourceBlock50KeysPart0Item0 : decide (((50,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((50,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock50RowsPart0Item1 : case5RowOk ((50,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((50,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock50RowsPart0Item0_batch).2)
theorem case5SourceBlock50KeysPart0Item1 : decide (((50,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((50,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock50RowsPart0 : case5RowsForBlock50Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock50Part0, List.all_cons, List.all_nil, case5SourceBlock50RowsPart0Item0, case5SourceBlock50RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock50KeysPart0 :
    case5RowsForBlock50Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((50,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock50KeysPart0Item0 (case5BoolAndTrue case5SourceBlock50KeysPart0Item1 rfl))

theorem case5SourceBlock50Rows :
    case5RangeCheck case5ActualBlockRowsOK 50 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock50.all case5RowOk) = true
  exact case5SourceBlock50RowsPart0

theorem case5SourceBlock50Keys :
    case5RangeCheck case5ActualBlockKeysOK 50 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock50.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock50KeysPart0


theorem case5SourceBlock51Enum :
    case5RangeCheck case5RowBlockCheck 51 1 = true :=
  case5BoundedRows_check 51 (by decide +kernel)

theorem case5SourceBlock51RowsPart0 : case5RowsForBlock51Part0.all case5RowOk = true := by simp [case5RowsForBlock51Part0]
theorem case5SourceBlock51KeysPart0 :
    case5RowsForBlock51Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock51Part0]

theorem case5SourceBlock51Rows :
    case5RangeCheck case5ActualBlockRowsOK 51 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock51.all case5RowOk) = true
  exact case5SourceBlock51RowsPart0

theorem case5SourceBlock51Keys :
    case5RangeCheck case5ActualBlockKeysOK 51 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock51.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock51KeysPart0


theorem case5SourceBlock52Enum :
    case5RangeCheck case5RowBlockCheck 52 1 = true :=
  case5BoundedRows_check 52 (by decide +kernel)

private theorem case5SourceBlock52RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 52) case5BEntry88.2) = true := by decide +kernel

theorem case5SourceBlock52RowsPart0Item0 : case5RowOk ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero case5SourceBlock52RowsPart0Item0_batch)
theorem case5SourceBlock52KeysPart0Item0 : decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock52RowsPart0 : case5RowsForBlock52Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock52Part0, List.all_cons, List.all_nil, case5SourceBlock52RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock52KeysPart0 :
    case5RowsForBlock52Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock52KeysPart0Item0 rfl)

theorem case5SourceBlock52Rows :
    case5RangeCheck case5ActualBlockRowsOK 52 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock52.all case5RowOk) = true
  exact case5SourceBlock52RowsPart0

theorem case5SourceBlock52Keys :
    case5RangeCheck case5ActualBlockKeysOK 52 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock52.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock52KeysPart0


theorem case5SourceBlock53Enum :
    case5RangeCheck case5RowBlockCheck 53 1 = true :=
  case5BoundedRows_check 53 (by decide +kernel)

private theorem case5SourceBlock53RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 53) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 53) case5BEntry89.2)) = true := by decide +kernel

theorem case5SourceBlock53RowsPart0Item0 : case5RowOk ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock53RowsPart0Item0_batch).1)
theorem case5SourceBlock53KeysPart0Item0 : decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock53RowsPart0Item1 : case5RowOk ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock53RowsPart0Item0_batch).2)
theorem case5SourceBlock53KeysPart0Item1 : decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock53RowsPart0 : case5RowsForBlock53Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock53Part0, List.all_cons, List.all_nil, case5SourceBlock53RowsPart0Item0, case5SourceBlock53RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock53KeysPart0 :
    case5RowsForBlock53Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock53KeysPart0Item0 (case5BoolAndTrue case5SourceBlock53KeysPart0Item1 rfl))

theorem case5SourceBlock53Rows :
    case5RangeCheck case5ActualBlockRowsOK 53 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock53.all case5RowOk) = true
  exact case5SourceBlock53RowsPart0

theorem case5SourceBlock53Keys :
    case5RangeCheck case5ActualBlockKeysOK 53 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock53.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock53KeysPart0


theorem case5SourceBlock54Enum :
    case5RangeCheck case5RowBlockCheck 54 1 = true :=
  case5BoundedRows_check 54 (by decide +kernel)

private theorem case5SourceBlock54RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 54) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 54) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 54) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 54) case5BEntry93.2))) = true := by decide +kernel

theorem case5SourceBlock54RowsPart0Item0 : case5RowOk ((54,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((54,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock54RowsPart0Item0_batch).1).1)
theorem case5SourceBlock54KeysPart0Item0 : decide (((54,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((54,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock54RowsPart0Item1 : case5RowOk ((54,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((54,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock54RowsPart0Item0_batch).1).2)
theorem case5SourceBlock54KeysPart0Item1 : decide (((54,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((54,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock54RowsPart0Item2 : case5RowOk ((54,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((54,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock54RowsPart0Item0_batch).2).1)
theorem case5SourceBlock54KeysPart0Item2 : decide (((54,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((54,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock54RowsPart0Item3 : case5RowOk ((54,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((54,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock54RowsPart0Item0_batch).2).2)
theorem case5SourceBlock54KeysPart0Item3 : decide (((54,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((54,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock54RowsPart0 : case5RowsForBlock54Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock54Part0, List.all_cons, List.all_nil, case5SourceBlock54RowsPart0Item0, case5SourceBlock54RowsPart0Item1, case5SourceBlock54RowsPart0Item2, case5SourceBlock54RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock54KeysPart0 :
    case5RowsForBlock54Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((54,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((54,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((54,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock54KeysPart0Item0 (case5BoolAndTrue case5SourceBlock54KeysPart0Item1 (case5BoolAndTrue case5SourceBlock54KeysPart0Item2 (case5BoolAndTrue case5SourceBlock54KeysPart0Item3 rfl))))

theorem case5SourceBlock54Rows :
    case5RangeCheck case5ActualBlockRowsOK 54 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock54.all case5RowOk) = true
  exact case5SourceBlock54RowsPart0

theorem case5SourceBlock54Keys :
    case5RangeCheck case5ActualBlockKeysOK 54 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock54.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock54KeysPart0


theorem case5SourceBlock55Enum :
    case5RangeCheck case5RowBlockCheck 55 1 = true :=
  case5BoundedRows_check 55 (by decide +kernel)

private theorem case5SourceBlock55RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry88.2) && ((sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry89.2) && (sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry90.2))) && (((sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry91.2) && (sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry93.2)) && ((sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry94.2) && (sparseRow (case5LookupBlock case5BlockCache 55) case5BEntry112.2)))) = true := by decide +kernel

theorem case5SourceBlock55RowsPart0Item0 : case5RowOk ((55,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).1).1)
theorem case5SourceBlock55KeysPart0Item0 : decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock55RowsPart0Item1 : case5RowOk ((55,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock55KeysPart0Item1 : decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock55RowsPart0Item2 : case5RowOk ((55,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock55KeysPart0Item2 : decide (((55,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock55RowsPart0Item3 : case5RowOk ((55,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock55KeysPart0Item3 : decide (((55,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry91 case5BEntryMem91 (by decide))

theorem case5SourceBlock55RowsPart0 : case5RowsForBlock55Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock55Part0, List.all_cons, List.all_nil, case5SourceBlock55RowsPart0Item0, case5SourceBlock55RowsPart0Item1, case5SourceBlock55RowsPart0Item2, case5SourceBlock55RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock55KeysPart0 :
    case5RowsForBlock55Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((55,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((55,⟨1,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock55KeysPart0Item0 (case5BoolAndTrue case5SourceBlock55KeysPart0Item1 (case5BoolAndTrue case5SourceBlock55KeysPart0Item2 (case5BoolAndTrue case5SourceBlock55KeysPart0Item3 rfl))))

theorem case5SourceBlock55RowsPart1Item0 : case5RowOk ((55,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock55KeysPart1Item0 : decide (((55,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock55RowsPart1Item1 : case5RowOk ((55,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock55KeysPart1Item1 : decide (((55,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry94 case5BEntryMem94 (by decide))

theorem case5SourceBlock55RowsPart1Item2 : case5RowOk ((55,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((55,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock55RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock55KeysPart1Item2 : decide (((55,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((55,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry112 case5BEntryMem112 (by decide))

theorem case5SourceBlock55RowsPart1 : case5RowsForBlock55Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock55Part1, List.all_cons, List.all_nil, case5SourceBlock55RowsPart1Item0, case5SourceBlock55RowsPart1Item1, case5SourceBlock55RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock55KeysPart1 :
    case5RowsForBlock55Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((55,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((55,⟨1,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((55,⟨1,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock55KeysPart1Item0 (case5BoolAndTrue case5SourceBlock55KeysPart1Item1 (case5BoolAndTrue case5SourceBlock55KeysPart1Item2 rfl)))

theorem case5SourceBlock55Rows :
    case5RangeCheck case5ActualBlockRowsOK 55 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock55.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock55RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock55RowsPart0 p hp

theorem case5SourceBlock55Keys :
    case5RangeCheck case5ActualBlockKeysOK 55 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock55.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock55 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock55KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock55KeysPart0 p hp


theorem case5SourceBlock56Enum :
    case5RangeCheck case5RowBlockCheck 56 1 = true :=
  case5BoundedRows_check 56 (by decide +kernel)

private theorem case5SourceBlock56RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 56) case5BEntry0.2) && (sparseRow (case5LookupBlock case5BlockCache 56) case5BEntry1.2)) && ((sparseRow (case5LookupBlock case5BlockCache 56) case5BEntry2.2) && (sparseRow (case5LookupBlock case5BlockCache 56) case5BEntry11.2))) = true := by decide +kernel

theorem case5SourceBlock56RowsPart0Item0 : case5RowOk ((56,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((56,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock56RowsPart0Item0_batch).1).1)
theorem case5SourceBlock56KeysPart0Item0 : decide (((56,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((56,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock56RowsPart0Item1 : case5RowOk ((56,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((56,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock56RowsPart0Item0_batch).1).2)
theorem case5SourceBlock56KeysPart0Item1 : decide (((56,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((56,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry1 case5BEntryMem1 (by decide))

theorem case5SourceBlock56RowsPart0Item2 : case5RowOk ((56,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((56,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock56RowsPart0Item0_batch).2).1)
theorem case5SourceBlock56KeysPart0Item2 : decide (((56,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((56,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry2 case5BEntryMem2 (by decide))

theorem case5SourceBlock56RowsPart0Item3 : case5RowOk ((56,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((56,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock56RowsPart0Item0_batch).2).2)
theorem case5SourceBlock56KeysPart0Item3 : decide (((56,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((56,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry11 case5BEntryMem11 (by decide))

theorem case5SourceBlock56RowsPart0 : case5RowsForBlock56Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock56Part0, List.all_cons, List.all_nil, case5SourceBlock56RowsPart0Item0, case5SourceBlock56RowsPart0Item1, case5SourceBlock56RowsPart0Item2, case5SourceBlock56RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock56KeysPart0 :
    case5RowsForBlock56Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((56,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((56,⟨1,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((56,⟨1,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((56,⟨1,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock56KeysPart0Item0 (case5BoolAndTrue case5SourceBlock56KeysPart0Item1 (case5BoolAndTrue case5SourceBlock56KeysPart0Item2 (case5BoolAndTrue case5SourceBlock56KeysPart0Item3 rfl))))

theorem case5SourceBlock56Rows :
    case5RangeCheck case5ActualBlockRowsOK 56 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock56.all case5RowOk) = true
  exact case5SourceBlock56RowsPart0

theorem case5SourceBlock56Keys :
    case5RangeCheck case5ActualBlockKeysOK 56 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock56.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock56KeysPart0


theorem case5SourceBlock57Enum :
    case5RangeCheck case5RowBlockCheck 57 1 = true :=
  case5BoundedRows_check 57 (by decide +kernel)

private theorem case5SourceBlock57RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 57) case5BEntry0.2) = true := by decide +kernel

theorem case5SourceBlock57RowsPart0Item0 : case5RowOk ((57,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((57,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0
    (by decide) (sparseRow_zero case5SourceBlock57RowsPart0Item0_batch)
theorem case5SourceBlock57KeysPart0Item0 : decide (((57,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((57,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry0 case5BEntryMem0 (by decide))

theorem case5SourceBlock57RowsPart0 : case5RowsForBlock57Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock57Part0, List.all_cons, List.all_nil, case5SourceBlock57RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock57KeysPart0 :
    case5RowsForBlock57Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨1,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock57KeysPart0Item0 rfl)

theorem case5SourceBlock57Rows :
    case5RangeCheck case5ActualBlockRowsOK 57 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock57.all case5RowOk) = true
  exact case5SourceBlock57RowsPart0

theorem case5SourceBlock57Keys :
    case5RangeCheck case5ActualBlockKeysOK 57 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock57.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock57KeysPart0


theorem case5SourceBlock58Enum :
    case5RangeCheck case5RowBlockCheck 58 1 = true :=
  case5BoundedRows_check 58 (by decide +kernel)

theorem case5SourceBlock58RowsPart0 : case5RowsForBlock58Part0.all case5RowOk = true := by simp [case5RowsForBlock58Part0]
theorem case5SourceBlock58KeysPart0 :
    case5RowsForBlock58Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock58Part0]

theorem case5SourceBlock58Rows :
    case5RangeCheck case5ActualBlockRowsOK 58 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock58.all case5RowOk) = true
  exact case5SourceBlock58RowsPart0

theorem case5SourceBlock58Keys :
    case5RangeCheck case5ActualBlockKeysOK 58 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock58.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock58KeysPart0


theorem case5SourceBlock59Enum :
    case5RangeCheck case5RowBlockCheck 59 1 = true :=
  case5BoundedRows_check 59 (by decide +kernel)

theorem case5SourceBlock59RowsPart0 : case5RowsForBlock59Part0.all case5RowOk = true := by simp [case5RowsForBlock59Part0]
theorem case5SourceBlock59KeysPart0 :
    case5RowsForBlock59Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock59Part0]

theorem case5SourceBlock59Rows :
    case5RangeCheck case5ActualBlockRowsOK 59 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock59.all case5RowOk) = true
  exact case5SourceBlock59RowsPart0

theorem case5SourceBlock59Keys :
    case5RangeCheck case5ActualBlockKeysOK 59 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock59.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock59KeysPart0


theorem case5SourceBlock60Enum :
    case5RangeCheck case5RowBlockCheck 60 1 = true :=
  case5BoundedRows_check 60 (by decide +kernel)

private theorem case5SourceBlock60RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 60) case5BEntry88.2) = true := by decide +kernel

theorem case5SourceBlock60RowsPart0Item0 : case5RowOk ((60,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((60,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero case5SourceBlock60RowsPart0Item0_batch)
theorem case5SourceBlock60KeysPart0Item0 : decide (((60,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((60,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock60RowsPart0 : case5RowsForBlock60Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock60Part0, List.all_cons, List.all_nil, case5SourceBlock60RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock60KeysPart0 :
    case5RowsForBlock60Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock60KeysPart0Item0 rfl)

theorem case5SourceBlock60Rows :
    case5RangeCheck case5ActualBlockRowsOK 60 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock60.all case5RowOk) = true
  exact case5SourceBlock60RowsPart0

theorem case5SourceBlock60Keys :
    case5RangeCheck case5ActualBlockKeysOK 60 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock60.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock60KeysPart0


theorem case5SourceBlock61Enum :
    case5RangeCheck case5RowBlockCheck 61 1 = true :=
  case5BoundedRows_check 61 (by decide +kernel)

private theorem case5SourceBlock61RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 61) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 61) case5BEntry89.2)) = true := by decide +kernel

theorem case5SourceBlock61RowsPart0Item0 : case5RowOk ((61,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((61,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock61RowsPart0Item0_batch).1)
theorem case5SourceBlock61KeysPart0Item0 : decide (((61,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((61,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock61RowsPart0Item1 : case5RowOk ((61,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((61,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock61RowsPart0Item0_batch).2)
theorem case5SourceBlock61KeysPart0Item1 : decide (((61,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((61,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock61RowsPart0 : case5RowsForBlock61Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock61Part0, List.all_cons, List.all_nil, case5SourceBlock61RowsPart0Item0, case5SourceBlock61RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock61KeysPart0 :
    case5RowsForBlock61Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((61,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((61,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock61KeysPart0Item0 (case5BoolAndTrue case5SourceBlock61KeysPart0Item1 rfl))

theorem case5SourceBlock61Rows :
    case5RangeCheck case5ActualBlockRowsOK 61 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock61.all case5RowOk) = true
  exact case5SourceBlock61RowsPart0

theorem case5SourceBlock61Keys :
    case5RangeCheck case5ActualBlockKeysOK 61 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock61.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock61KeysPart0


theorem case5SourceBlock62Enum :
    case5RangeCheck case5RowBlockCheck 62 1 = true :=
  case5BoundedRows_check 62 (by decide +kernel)

private theorem case5SourceBlock62RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 62) case5BEntry88.2) && (sparseRow (case5LookupBlock case5BlockCache 62) case5BEntry89.2)) && ((sparseRow (case5LookupBlock case5BlockCache 62) case5BEntry90.2) && (sparseRow (case5LookupBlock case5BlockCache 62) case5BEntry93.2))) = true := by decide +kernel

theorem case5SourceBlock62RowsPart0Item0 : case5RowOk ((62,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((62,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock62RowsPart0Item0_batch).1).1)
theorem case5SourceBlock62KeysPart0Item0 : decide (((62,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((62,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry88 case5BEntryMem88 (by decide))

theorem case5SourceBlock62RowsPart0Item1 : case5RowOk ((62,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((62,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock62RowsPart0Item0_batch).1).2)
theorem case5SourceBlock62KeysPart0Item1 : decide (((62,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((62,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry89 case5BEntryMem89 (by decide))

theorem case5SourceBlock62RowsPart0Item2 : case5RowOk ((62,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((62,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock62RowsPart0Item0_batch).2).1)
theorem case5SourceBlock62KeysPart0Item2 : decide (((62,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((62,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry90 case5BEntryMem90 (by decide))

theorem case5SourceBlock62RowsPart0Item3 : case5RowOk ((62,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((62,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock62RowsPart0Item0_batch).2).2)
theorem case5SourceBlock62KeysPart0Item3 : decide (((62,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((62,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry93 case5BEntryMem93 (by decide))

theorem case5SourceBlock62RowsPart0 : case5RowsForBlock62Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock62Part0, List.all_cons, List.all_nil, case5SourceBlock62RowsPart0Item0, case5SourceBlock62RowsPart0Item1, case5SourceBlock62RowsPart0Item2, case5SourceBlock62RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock62KeysPart0 :
    case5RowsForBlock62Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((62,⟨1,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((62,⟨1,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((62,⟨1,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((62,⟨1,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock62KeysPart0Item0 (case5BoolAndTrue case5SourceBlock62KeysPart0Item1 (case5BoolAndTrue case5SourceBlock62KeysPart0Item2 (case5BoolAndTrue case5SourceBlock62KeysPart0Item3 rfl))))

theorem case5SourceBlock62Rows :
    case5RangeCheck case5ActualBlockRowsOK 62 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock62.all case5RowOk) = true
  exact case5SourceBlock62RowsPart0

theorem case5SourceBlock62Keys :
    case5RangeCheck case5ActualBlockKeysOK 62 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock62.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock62KeysPart0

end Conjectures.Erdos.P931.FourThree
