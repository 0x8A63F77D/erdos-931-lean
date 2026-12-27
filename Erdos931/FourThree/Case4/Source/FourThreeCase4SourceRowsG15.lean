module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock47Enum :
    case4RangeCheck case4RowBlockCheck 47 1 = true :=
  case4BoundedRows_check 47 (by decide +kernel)

private theorem case4SourceBlock47RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry71.2)))) = true := by decide +kernel

theorem case4SourceBlock47RowsPart0Item0 : case4RowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock47KeysPart0Item0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock47RowsPart0Item1 : case4RowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock47KeysPart0Item1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock47RowsPart0Item2 : case4RowOk ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock47KeysPart0Item2 : decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock47RowsPart0Item3 : case4RowOk ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock47KeysPart0Item3 : decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock47RowsPart0 : case4RowsForBlock47Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock47Part0, List.all_cons, List.all_nil, case4SourceBlock47RowsPart0Item0, case4SourceBlock47RowsPart0Item1, case4SourceBlock47RowsPart0Item2, case4SourceBlock47RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock47KeysPart0 :
    case4RowsForBlock47Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock47KeysPart0Item0 (case4BoolAndTrue case4SourceBlock47KeysPart0Item1 (case4BoolAndTrue case4SourceBlock47KeysPart0Item2 (case4BoolAndTrue case4SourceBlock47KeysPart0Item3 rfl))))

theorem case4SourceBlock47RowsPart1Item0 : case4RowOk ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock47KeysPart1Item0 : decide (((47,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock47RowsPart1Item1 : case4RowOk ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock47KeysPart1Item1 : decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock47RowsPart1Item2 : case4RowOk ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock47KeysPart1Item2 : decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock47RowsPart1Item3 : case4RowOk ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock47RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock47KeysPart1Item3 : decide (((47,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock47RowsPart1 : case4RowsForBlock47Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock47Part1, List.all_cons, List.all_nil, case4SourceBlock47RowsPart1Item0, case4SourceBlock47RowsPart1Item1, case4SourceBlock47RowsPart1Item2, case4SourceBlock47RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock47KeysPart1 :
    case4RowsForBlock47Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock47KeysPart1Item0 (case4BoolAndTrue case4SourceBlock47KeysPart1Item1 (case4BoolAndTrue case4SourceBlock47KeysPart1Item2 (case4BoolAndTrue case4SourceBlock47KeysPart1Item3 rfl))))

private theorem case4SourceBlock47RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 47) case4BEntry91.2)) = true := by decide +kernel

theorem case4SourceBlock47RowsPart2Item0 : case4RowOk ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock47RowsPart2Item0_batch).1)
theorem case4SourceBlock47KeysPart2Item0 : decide (((47,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock47RowsPart2Item1 : case4RowOk ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock47RowsPart2Item0_batch).2)
theorem case4SourceBlock47KeysPart2Item1 : decide (((47,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((47,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock47RowsPart2 : case4RowsForBlock47Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock47Part2, List.all_cons, List.all_nil, case4SourceBlock47RowsPart2Item0, case4SourceBlock47RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock47KeysPart2 :
    case4RowsForBlock47Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((47,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((47,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock47KeysPart2Item0 (case4BoolAndTrue case4SourceBlock47KeysPart2Item1 rfl))

theorem case4SourceBlock47Rows :
    case4RangeCheck case4ActualBlockRowsOK 47 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock47.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock47RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock47RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock47RowsPart0 p hp

theorem case4SourceBlock47Keys :
    case4RangeCheck case4ActualBlockKeysOK 47 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock47.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock47 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock47KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock47KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock47KeysPart0 p hp


theorem case4SourceBlock48Enum :
    case4RangeCheck case4RowBlockCheck 48 1 = true :=
  case4BoundedRows_check 48 (by decide +kernel)

private theorem case4SourceBlock48RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 48) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 48) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 48) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 48) case4BEntry11.2))) = true := by decide +kernel

theorem case4SourceBlock48RowsPart0Item0 : case4RowOk ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock48RowsPart0Item0_batch).1).1)
theorem case4SourceBlock48KeysPart0Item0 : decide (((48,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((48,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock48RowsPart0Item1 : case4RowOk ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock48RowsPart0Item0_batch).1).2)
theorem case4SourceBlock48KeysPart0Item1 : decide (((48,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((48,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock48RowsPart0Item2 : case4RowOk ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock48RowsPart0Item0_batch).2).1)
theorem case4SourceBlock48KeysPart0Item2 : decide (((48,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((48,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock48RowsPart0Item3 : case4RowOk ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock48RowsPart0Item0_batch).2).2)
theorem case4SourceBlock48KeysPart0Item3 : decide (((48,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((48,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock48RowsPart0 : case4RowsForBlock48Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock48Part0, List.all_cons, List.all_nil, case4SourceBlock48RowsPart0Item0, case4SourceBlock48RowsPart0Item1, case4SourceBlock48RowsPart0Item2, case4SourceBlock48RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock48KeysPart0 :
    case4RowsForBlock48Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((48,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((48,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock48KeysPart0Item0 (case4BoolAndTrue case4SourceBlock48KeysPart0Item1 (case4BoolAndTrue case4SourceBlock48KeysPart0Item2 (case4BoolAndTrue case4SourceBlock48KeysPart0Item3 rfl))))

theorem case4SourceBlock48Rows :
    case4RangeCheck case4ActualBlockRowsOK 48 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock48.all case4RowOk) = true
  exact case4SourceBlock48RowsPart0

theorem case4SourceBlock48Keys :
    case4RangeCheck case4ActualBlockKeysOK 48 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock48.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock48KeysPart0


theorem case4SourceBlock49Enum :
    case4RangeCheck case4RowBlockCheck 49 1 = true :=
  case4BoundedRows_check 49 (by decide +kernel)

private theorem case4SourceBlock49RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 49) case4BEntry0.2) = true := by decide +kernel

theorem case4SourceBlock49RowsPart0Item0 : case4RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero case4SourceBlock49RowsPart0Item0_batch)
theorem case4SourceBlock49KeysPart0Item0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock49RowsPart0 : case4RowsForBlock49Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock49Part0, List.all_cons, List.all_nil, case4SourceBlock49RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock49KeysPart0 :
    case4RowsForBlock49Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock49KeysPart0Item0 rfl)

theorem case4SourceBlock49Rows :
    case4RangeCheck case4ActualBlockRowsOK 49 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock49.all case4RowOk) = true
  exact case4SourceBlock49RowsPart0

theorem case4SourceBlock49Keys :
    case4RangeCheck case4ActualBlockKeysOK 49 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock49.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock49KeysPart0


theorem case4SourceBlock50Enum :
    case4RangeCheck case4RowBlockCheck 50 1 = true :=
  case4BoundedRows_check 50 (by decide +kernel)

private theorem case4SourceBlock50RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 50) case4BEntry62.2) = true := by decide +kernel

theorem case4SourceBlock50RowsPart0Item0 : case4RowOk ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero case4SourceBlock50RowsPart0Item0_batch)
theorem case4SourceBlock50KeysPart0Item0 : decide (((50,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((50,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock50RowsPart0 : case4RowsForBlock50Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock50Part0, List.all_cons, List.all_nil, case4SourceBlock50RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock50KeysPart0 :
    case4RowsForBlock50Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((50,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock50KeysPart0Item0 rfl)

theorem case4SourceBlock50Rows :
    case4RangeCheck case4ActualBlockRowsOK 50 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock50.all case4RowOk) = true
  exact case4SourceBlock50RowsPart0

theorem case4SourceBlock50Keys :
    case4RangeCheck case4ActualBlockKeysOK 50 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock50.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock50KeysPart0


theorem case4SourceBlock51Enum :
    case4RangeCheck case4RowBlockCheck 51 1 = true :=
  case4BoundedRows_check 51 (by decide +kernel)

private theorem case4SourceBlock51RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 51) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 51) case4BEntry63.2)) = true := by decide +kernel

theorem case4SourceBlock51RowsPart0Item0 : case4RowOk ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock51RowsPart0Item0_batch).1)
theorem case4SourceBlock51KeysPart0Item0 : decide (((51,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((51,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock51RowsPart0Item1 : case4RowOk ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock51RowsPart0Item0_batch).2)
theorem case4SourceBlock51KeysPart0Item1 : decide (((51,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((51,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock51RowsPart0 : case4RowsForBlock51Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock51Part0, List.all_cons, List.all_nil, case4SourceBlock51RowsPart0Item0, case4SourceBlock51RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock51KeysPart0 :
    case4RowsForBlock51Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((51,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((51,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock51KeysPart0Item0 (case4BoolAndTrue case4SourceBlock51KeysPart0Item1 rfl))

theorem case4SourceBlock51Rows :
    case4RangeCheck case4ActualBlockRowsOK 51 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock51.all case4RowOk) = true
  exact case4SourceBlock51RowsPart0

theorem case4SourceBlock51Keys :
    case4RangeCheck case4ActualBlockKeysOK 51 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock51.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock51KeysPart0


theorem case4SourceBlock52Enum :
    case4RangeCheck case4RowBlockCheck 52 1 = true :=
  case4BoundedRows_check 52 (by decide +kernel)

private theorem case4SourceBlock52RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 52) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 52) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 52) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 52) case4BEntry69.2))) = true := by decide +kernel

theorem case4SourceBlock52RowsPart0Item0 : case4RowOk ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock52RowsPart0Item0_batch).1).1)
theorem case4SourceBlock52KeysPart0Item0 : decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((52,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock52RowsPart0Item1 : case4RowOk ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock52RowsPart0Item0_batch).1).2)
theorem case4SourceBlock52KeysPart0Item1 : decide (((52,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((52,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock52RowsPart0Item2 : case4RowOk ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock52RowsPart0Item0_batch).2).1)
theorem case4SourceBlock52KeysPart0Item2 : decide (((52,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((52,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock52RowsPart0Item3 : case4RowOk ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock52RowsPart0Item0_batch).2).2)
theorem case4SourceBlock52KeysPart0Item3 : decide (((52,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((52,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock52RowsPart0 : case4RowsForBlock52Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock52Part0, List.all_cons, List.all_nil, case4SourceBlock52RowsPart0Item0, case4SourceBlock52RowsPart0Item1, case4SourceBlock52RowsPart0Item2, case4SourceBlock52RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock52KeysPart0 :
    case4RowsForBlock52Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((52,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((52,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock52KeysPart0Item0 (case4BoolAndTrue case4SourceBlock52KeysPart0Item1 (case4BoolAndTrue case4SourceBlock52KeysPart0Item2 (case4BoolAndTrue case4SourceBlock52KeysPart0Item3 rfl))))

theorem case4SourceBlock52Rows :
    case4RangeCheck case4ActualBlockRowsOK 52 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock52.all case4RowOk) = true
  exact case4SourceBlock52RowsPart0

theorem case4SourceBlock52Keys :
    case4RangeCheck case4ActualBlockKeysOK 52 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock52.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock52KeysPart0


theorem case4SourceBlock53Enum :
    case4RangeCheck case4RowBlockCheck 53 1 = true :=
  case4BoundedRows_check 53 (by decide +kernel)

private theorem case4SourceBlock53RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry62.2) && ((sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry64.2))) && ((sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry65.2) && ((sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 53) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock53RowsPart0Item0 : case4RowOk ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).1).1)
theorem case4SourceBlock53KeysPart0Item0 : decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock53RowsPart0Item1 : case4RowOk ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock53KeysPart0Item1 : decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock53RowsPart0Item2 : case4RowOk ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock53KeysPart0Item2 : decide (((53,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock53RowsPart0Item3 : case4RowOk ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).2).1)
theorem case4SourceBlock53KeysPart0Item3 : decide (((53,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock53RowsPart0 : case4RowsForBlock53Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock53Part0, List.all_cons, List.all_nil, case4SourceBlock53RowsPart0Item0, case4SourceBlock53RowsPart0Item1, case4SourceBlock53RowsPart0Item2, case4SourceBlock53RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock53KeysPart0 :
    case4RowsForBlock53Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock53KeysPart0Item0 (case4BoolAndTrue case4SourceBlock53KeysPart0Item1 (case4BoolAndTrue case4SourceBlock53KeysPart0Item2 (case4BoolAndTrue case4SourceBlock53KeysPart0Item3 rfl))))

theorem case4SourceBlock53RowsPart1Item0 : case4RowOk ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock53KeysPart1Item0 : decide (((53,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock53RowsPart1Item1 : case4RowOk ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock53RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock53KeysPart1Item1 : decide (((53,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((53,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock53RowsPart1 : case4RowsForBlock53Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock53Part1, List.all_cons, List.all_nil, case4SourceBlock53RowsPart1Item0, case4SourceBlock53RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock53KeysPart1 :
    case4RowsForBlock53Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((53,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((53,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock53KeysPart1Item0 (case4BoolAndTrue case4SourceBlock53KeysPart1Item1 rfl))

theorem case4SourceBlock53Rows :
    case4RangeCheck case4ActualBlockRowsOK 53 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock53.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock53RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock53RowsPart0 p hp

theorem case4SourceBlock53Keys :
    case4RangeCheck case4ActualBlockKeysOK 53 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock53.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock53 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock53KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock53KeysPart0 p hp


theorem case4SourceBlock54Enum :
    case4RangeCheck case4RowBlockCheck 54 1 = true :=
  case4BoundedRows_check 54 (by decide +kernel)

private theorem case4SourceBlock54RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 54) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 54) case4BEntry1.2)) = true := by decide +kernel

theorem case4SourceBlock54RowsPart0Item0 : case4RowOk ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock54RowsPart0Item0_batch).1)
theorem case4SourceBlock54KeysPart0Item0 : decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock54RowsPart0Item1 : case4RowOk ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock54RowsPart0Item0_batch).2)
theorem case4SourceBlock54KeysPart0Item1 : decide (((54,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock54RowsPart0 : case4RowsForBlock54Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock54Part0, List.all_cons, List.all_nil, case4SourceBlock54RowsPart0Item0, case4SourceBlock54RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock54KeysPart0 :
    case4RowsForBlock54Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((54,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock54KeysPart0Item0 (case4BoolAndTrue case4SourceBlock54KeysPart0Item1 rfl))

theorem case4SourceBlock54Rows :
    case4RangeCheck case4ActualBlockRowsOK 54 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock54.all case4RowOk) = true
  exact case4SourceBlock54RowsPart0

theorem case4SourceBlock54Keys :
    case4RangeCheck case4ActualBlockKeysOK 54 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock54.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock54KeysPart0


theorem case4SourceBlock55Enum :
    case4RangeCheck case4RowBlockCheck 55 1 = true :=
  case4BoundedRows_check 55 (by decide +kernel)

theorem case4SourceBlock55RowsPart0 : case4RowsForBlock55Part0.all case4RowOk = true := by simp [case4RowsForBlock55Part0]
theorem case4SourceBlock55KeysPart0 :
    case4RowsForBlock55Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock55Part0]

theorem case4SourceBlock55Rows :
    case4RangeCheck case4ActualBlockRowsOK 55 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock55.all case4RowOk) = true
  exact case4SourceBlock55RowsPart0

theorem case4SourceBlock55Keys :
    case4RangeCheck case4ActualBlockKeysOK 55 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock55.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock55KeysPart0


theorem case4SourceBlock56Enum :
    case4RangeCheck case4RowBlockCheck 56 1 = true :=
  case4BoundedRows_check 56 (by decide +kernel)

theorem case4SourceBlock56RowsPart0 : case4RowsForBlock56Part0.all case4RowOk = true := by simp [case4RowsForBlock56Part0]
theorem case4SourceBlock56KeysPart0 :
    case4RowsForBlock56Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock56Part0]

theorem case4SourceBlock56Rows :
    case4RangeCheck case4ActualBlockRowsOK 56 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock56.all case4RowOk) = true
  exact case4SourceBlock56RowsPart0

theorem case4SourceBlock56Keys :
    case4RangeCheck case4ActualBlockKeysOK 56 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock56.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock56KeysPart0


theorem case4SourceBlock57Enum :
    case4RangeCheck case4RowBlockCheck 57 1 = true :=
  case4BoundedRows_check 57 (by decide +kernel)

private theorem case4SourceBlock57RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 57) case4BEntry62.2) = true := by decide +kernel

theorem case4SourceBlock57RowsPart0Item0 : case4RowOk ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero case4SourceBlock57RowsPart0Item0_batch)
theorem case4SourceBlock57KeysPart0Item0 : decide (((57,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((57,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock57RowsPart0 : case4RowsForBlock57Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock57Part0, List.all_cons, List.all_nil, case4SourceBlock57RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock57KeysPart0 :
    case4RowsForBlock57Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((57,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock57KeysPart0Item0 rfl)

theorem case4SourceBlock57Rows :
    case4RangeCheck case4ActualBlockRowsOK 57 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock57.all case4RowOk) = true
  exact case4SourceBlock57RowsPart0

theorem case4SourceBlock57Keys :
    case4RangeCheck case4ActualBlockKeysOK 57 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock57.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock57KeysPart0


theorem case4SourceBlock58Enum :
    case4RangeCheck case4RowBlockCheck 58 1 = true :=
  case4BoundedRows_check 58 (by decide +kernel)

private theorem case4SourceBlock58RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 58) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 58) case4BEntry63.2)) = true := by decide +kernel

theorem case4SourceBlock58RowsPart0Item0 : case4RowOk ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock58RowsPart0Item0_batch).1)
theorem case4SourceBlock58KeysPart0Item0 : decide (((58,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock58RowsPart0Item1 : case4RowOk ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock58RowsPart0Item0_batch).2)
theorem case4SourceBlock58KeysPart0Item1 : decide (((58,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((58,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock58RowsPart0 : case4RowsForBlock58Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock58Part0, List.all_cons, List.all_nil, case4SourceBlock58RowsPart0Item0, case4SourceBlock58RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock58KeysPart0 :
    case4RowsForBlock58Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((58,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((58,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock58KeysPart0Item0 (case4BoolAndTrue case4SourceBlock58KeysPart0Item1 rfl))

theorem case4SourceBlock58Rows :
    case4RangeCheck case4ActualBlockRowsOK 58 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock58.all case4RowOk) = true
  exact case4SourceBlock58RowsPart0

theorem case4SourceBlock58Keys :
    case4RangeCheck case4ActualBlockKeysOK 58 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock58.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock58KeysPart0


theorem case4SourceBlock59Enum :
    case4RangeCheck case4RowBlockCheck 59 1 = true :=
  case4BoundedRows_check 59 (by decide +kernel)

private theorem case4SourceBlock59RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 59) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 59) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 59) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 59) case4BEntry69.2))) = true := by decide +kernel

theorem case4SourceBlock59RowsPart0Item0 : case4RowOk ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock59RowsPart0Item0_batch).1).1)
theorem case4SourceBlock59KeysPart0Item0 : decide (((59,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock59RowsPart0Item1 : case4RowOk ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock59RowsPart0Item0_batch).1).2)
theorem case4SourceBlock59KeysPart0Item1 : decide (((59,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock59RowsPart0Item2 : case4RowOk ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock59RowsPart0Item0_batch).2).1)
theorem case4SourceBlock59KeysPart0Item2 : decide (((59,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((59,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock59RowsPart0Item3 : case4RowOk ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock59RowsPart0Item0_batch).2).2)
theorem case4SourceBlock59KeysPart0Item3 : decide (((59,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((59,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock59RowsPart0 : case4RowsForBlock59Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock59Part0, List.all_cons, List.all_nil, case4SourceBlock59RowsPart0Item0, case4SourceBlock59RowsPart0Item1, case4SourceBlock59RowsPart0Item2, case4SourceBlock59RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock59KeysPart0 :
    case4RowsForBlock59Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((59,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((59,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock59KeysPart0Item0 (case4BoolAndTrue case4SourceBlock59KeysPart0Item1 (case4BoolAndTrue case4SourceBlock59KeysPart0Item2 (case4BoolAndTrue case4SourceBlock59KeysPart0Item3 rfl))))

theorem case4SourceBlock59Rows :
    case4RangeCheck case4ActualBlockRowsOK 59 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock59.all case4RowOk) = true
  exact case4SourceBlock59RowsPart0

theorem case4SourceBlock59Keys :
    case4RangeCheck case4ActualBlockKeysOK 59 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock59.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock59KeysPart0


theorem case4SourceBlock60Enum :
    case4RangeCheck case4RowBlockCheck 60 1 = true :=
  case4BoundedRows_check 60 (by decide +kernel)

private theorem case4SourceBlock60RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 60) case4BEntry0.2) = true := by decide +kernel

theorem case4SourceBlock60RowsPart0Item0 : case4RowOk ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero case4SourceBlock60RowsPart0Item0_batch)
theorem case4SourceBlock60KeysPart0Item0 : decide (((60,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock60RowsPart0 : case4RowsForBlock60Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock60Part0, List.all_cons, List.all_nil, case4SourceBlock60RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock60KeysPart0 :
    case4RowsForBlock60Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((60,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock60KeysPart0Item0 rfl)

theorem case4SourceBlock60Rows :
    case4RangeCheck case4ActualBlockRowsOK 60 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock60.all case4RowOk) = true
  exact case4SourceBlock60RowsPart0

theorem case4SourceBlock60Keys :
    case4RangeCheck case4ActualBlockKeysOK 60 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock60.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock60KeysPart0


theorem case4SourceBlock61Enum :
    case4RangeCheck case4RowBlockCheck 61 1 = true :=
  case4BoundedRows_check 61 (by decide +kernel)

theorem case4SourceBlock61RowsPart0 : case4RowsForBlock61Part0.all case4RowOk = true := by simp [case4RowsForBlock61Part0]
theorem case4SourceBlock61KeysPart0 :
    case4RowsForBlock61Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock61Part0]

theorem case4SourceBlock61Rows :
    case4RangeCheck case4ActualBlockRowsOK 61 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock61.all case4RowOk) = true
  exact case4SourceBlock61RowsPart0

theorem case4SourceBlock61Keys :
    case4RangeCheck case4ActualBlockKeysOK 61 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock61.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock61KeysPart0


theorem case4SourceBlock62Enum :
    case4RangeCheck case4RowBlockCheck 62 1 = true :=
  case4BoundedRows_check 62 (by decide +kernel)

theorem case4SourceBlock62RowsPart0 : case4RowsForBlock62Part0.all case4RowOk = true := by simp [case4RowsForBlock62Part0]
theorem case4SourceBlock62KeysPart0 :
    case4RowsForBlock62Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock62Part0]

theorem case4SourceBlock62Rows :
    case4RangeCheck case4ActualBlockRowsOK 62 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock62.all case4RowOk) = true
  exact case4SourceBlock62RowsPart0

theorem case4SourceBlock62Keys :
    case4RangeCheck case4ActualBlockKeysOK 62 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock62.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock62KeysPart0

end Conjectures.Erdos.P931.FourThree
