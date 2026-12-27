module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock27Enum :
    case4RangeCheck case4RowBlockCheck 27 1 = true :=
  case4BoundedRows_check 27 (by decide +kernel)

private theorem case4SourceBlock27RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry64.2))) && (((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry65.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry66.2)) && ((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry67.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock27RowsPart0Item0 : case4RowOk ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock27KeysPart0Item0 : decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock27RowsPart0Item1 : case4RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock27KeysPart0Item1 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock27RowsPart0Item2 : case4RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock27KeysPart0Item2 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock27RowsPart0Item3 : case4RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock27KeysPart0Item3 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock27RowsPart0 : case4RowsForBlock27Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock27Part0, List.all_cons, List.all_nil, case4SourceBlock27RowsPart0Item0, case4SourceBlock27RowsPart0Item1, case4SourceBlock27RowsPart0Item2, case4SourceBlock27RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock27KeysPart0 :
    case4RowsForBlock27Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock27KeysPart0Item0 (case4BoolAndTrue case4SourceBlock27KeysPart0Item1 (case4BoolAndTrue case4SourceBlock27KeysPart0Item2 (case4BoolAndTrue case4SourceBlock27KeysPart0Item3 rfl))))

theorem case4SourceBlock27RowsPart1Item0 : case4RowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock27KeysPart1Item0 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock27RowsPart1Item1 : case4RowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock27KeysPart1Item1 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock27RowsPart1Item2 : case4RowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock27KeysPart1Item2 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock27RowsPart1Item3 : case4RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock27KeysPart1Item3 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock27RowsPart1 : case4RowsForBlock27Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock27Part1, List.all_cons, List.all_nil, case4SourceBlock27RowsPart1Item0, case4SourceBlock27RowsPart1Item1, case4SourceBlock27RowsPart1Item2, case4SourceBlock27RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock27KeysPart1 :
    case4RowsForBlock27Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock27KeysPart1Item0 (case4BoolAndTrue case4SourceBlock27KeysPart1Item1 (case4BoolAndTrue case4SourceBlock27KeysPart1Item2 (case4BoolAndTrue case4SourceBlock27KeysPart1Item3 rfl))))

private theorem case4SourceBlock27RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry72.2) && ((sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 27) case4BEntry75.2)))) = true := by decide +kernel

theorem case4SourceBlock27RowsPart2Item0 : case4RowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart2Item0_batch).1).1)
theorem case4SourceBlock27KeysPart2Item0 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock27RowsPart2Item1 : case4RowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart2Item0_batch).1).2)
theorem case4SourceBlock27KeysPart2Item1 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock27RowsPart2Item2 : case4RowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart2Item0_batch).2).1)
theorem case4SourceBlock27KeysPart2Item2 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock27RowsPart2Item3 : case4RowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock27KeysPart2Item3 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock27RowsPart2 : case4RowsForBlock27Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock27Part2, List.all_cons, List.all_nil, case4SourceBlock27RowsPart2Item0, case4SourceBlock27RowsPart2Item1, case4SourceBlock27RowsPart2Item2, case4SourceBlock27RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock27KeysPart2 :
    case4RowsForBlock27Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock27KeysPart2Item0 (case4BoolAndTrue case4SourceBlock27KeysPart2Item1 (case4BoolAndTrue case4SourceBlock27KeysPart2Item2 (case4BoolAndTrue case4SourceBlock27KeysPart2Item3 rfl))))

theorem case4SourceBlock27RowsPart3Item0 : case4RowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock27RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock27KeysPart3Item0 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((27,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock27RowsPart3 : case4RowsForBlock27Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock27Part3, List.all_cons, List.all_nil, case4SourceBlock27RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock27KeysPart3 :
    case4RowsForBlock27Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock27KeysPart3Item0 rfl)

theorem case4SourceBlock27Rows :
    case4RangeCheck case4ActualBlockRowsOK 27 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock27.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock27RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock27RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock27RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock27RowsPart0 p hp

theorem case4SourceBlock27Keys :
    case4RangeCheck case4ActualBlockKeysOK 27 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock27.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock27 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock27KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock27KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock27KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock27KeysPart0 p hp


theorem case4SourceBlock28Enum :
    case4RangeCheck case4RowBlockCheck 28 1 = true :=
  case4BoundedRows_check 28 (by decide +kernel)

private theorem case4SourceBlock28RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock28RowsPart0Item0 : case4RowOk ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock28KeysPart0Item0 : decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock28RowsPart0Item1 : case4RowOk ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock28KeysPart0Item1 : decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock28RowsPart0Item2 : case4RowOk ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock28KeysPart0Item2 : decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock28RowsPart0Item3 : case4RowOk ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock28KeysPart0Item3 : decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock28RowsPart0 : case4RowsForBlock28Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock28Part0, List.all_cons, List.all_nil, case4SourceBlock28RowsPart0Item0, case4SourceBlock28RowsPart0Item1, case4SourceBlock28RowsPart0Item2, case4SourceBlock28RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock28KeysPart0 :
    case4RowsForBlock28Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock28KeysPart0Item0 (case4BoolAndTrue case4SourceBlock28KeysPart0Item1 (case4BoolAndTrue case4SourceBlock28KeysPart0Item2 (case4BoolAndTrue case4SourceBlock28KeysPart0Item3 rfl))))

theorem case4SourceBlock28RowsPart1Item0 : case4RowOk ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock28KeysPart1Item0 : decide (((28,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock28RowsPart1Item1 : case4RowOk ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock28KeysPart1Item1 : decide (((28,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock28RowsPart1Item2 : case4RowOk ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock28KeysPart1Item2 : decide (((28,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock28RowsPart1Item3 : case4RowOk ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock28KeysPart1Item3 : decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock28RowsPart1 : case4RowsForBlock28Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock28Part1, List.all_cons, List.all_nil, case4SourceBlock28RowsPart1Item0, case4SourceBlock28RowsPart1Item1, case4SourceBlock28RowsPart1Item2, case4SourceBlock28RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock28KeysPart1 :
    case4RowsForBlock28Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock28KeysPart1Item0 (case4BoolAndTrue case4SourceBlock28KeysPart1Item1 (case4BoolAndTrue case4SourceBlock28KeysPart1Item2 (case4BoolAndTrue case4SourceBlock28KeysPart1Item3 rfl))))

private theorem case4SourceBlock28RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry73.2))) && (((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry75.2)) && ((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry77.2)))) = true := by decide +kernel

theorem case4SourceBlock28RowsPart2Item0 : case4RowOk ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock28KeysPart2Item0 : decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock28RowsPart2Item1 : case4RowOk ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock28KeysPart2Item1 : decide (((28,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock28RowsPart2Item2 : case4RowOk ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock28KeysPart2Item2 : decide (((28,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock28RowsPart2Item3 : case4RowOk ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock28KeysPart2Item3 : decide (((28,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock28RowsPart2 : case4RowsForBlock28Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock28Part2, List.all_cons, List.all_nil, case4SourceBlock28RowsPart2Item0, case4SourceBlock28RowsPart2Item1, case4SourceBlock28RowsPart2Item2, case4SourceBlock28RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock28KeysPart2 :
    case4RowsForBlock28Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock28KeysPart2Item0 (case4BoolAndTrue case4SourceBlock28KeysPart2Item1 (case4BoolAndTrue case4SourceBlock28KeysPart2Item2 (case4BoolAndTrue case4SourceBlock28KeysPart2Item3 rfl))))

theorem case4SourceBlock28RowsPart3Item0 : case4RowOk ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock28KeysPart3Item0 : decide (((28,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock28RowsPart3Item1 : case4RowOk ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock28KeysPart3Item1 : decide (((28,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock28RowsPart3Item2 : case4RowOk ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock28KeysPart3Item2 : decide (((28,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock28RowsPart3Item3 : case4RowOk ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock28RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock28KeysPart3Item3 : decide (((28,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock28RowsPart3 : case4RowsForBlock28Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock28Part3, List.all_cons, List.all_nil, case4SourceBlock28RowsPart3Item0, case4SourceBlock28RowsPart3Item1, case4SourceBlock28RowsPart3Item2, case4SourceBlock28RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock28KeysPart3 :
    case4RowsForBlock28Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock28KeysPart3Item0 (case4BoolAndTrue case4SourceBlock28KeysPart3Item1 (case4BoolAndTrue case4SourceBlock28KeysPart3Item2 (case4BoolAndTrue case4SourceBlock28KeysPart3Item3 rfl))))

private theorem case4SourceBlock28RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 28) case4BEntry92.2)) = true := by decide +kernel

theorem case4SourceBlock28RowsPart4Item0 : case4RowOk ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock28RowsPart4Item0_batch).1)
theorem case4SourceBlock28KeysPart4Item0 : decide (((28,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock28RowsPart4Item1 : case4RowOk ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock28RowsPart4Item0_batch).2)
theorem case4SourceBlock28KeysPart4Item1 : decide (((28,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((28,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock28RowsPart4 : case4RowsForBlock28Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock28Part4, List.all_cons, List.all_nil, case4SourceBlock28RowsPart4Item0, case4SourceBlock28RowsPart4Item1, Bool.true_and]

theorem case4SourceBlock28KeysPart4 :
    case4RowsForBlock28Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((28,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((28,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock28KeysPart4Item0 (case4BoolAndTrue case4SourceBlock28KeysPart4Item1 rfl))

theorem case4SourceBlock28Rows :
    case4RangeCheck case4ActualBlockRowsOK 28 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock28.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock28RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock28RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock28RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock28RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock28RowsPart0 p hp

theorem case4SourceBlock28Keys :
    case4RangeCheck case4ActualBlockKeysOK 28 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock28.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock28 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock28KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock28KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock28KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock28KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock28KeysPart0 p hp


theorem case4SourceBlock29Enum :
    case4RangeCheck case4RowBlockCheck 29 1 = true :=
  case4BoundedRows_check 29 (by decide +kernel)

private theorem case4SourceBlock29RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry80.2)))) = true := by decide +kernel

theorem case4SourceBlock29RowsPart0Item0 : case4RowOk ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock29KeysPart0Item0 : decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock29RowsPart0Item1 : case4RowOk ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock29KeysPart0Item1 : decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock29RowsPart0Item2 : case4RowOk ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock29KeysPart0Item2 : decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock29RowsPart0Item3 : case4RowOk ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock29KeysPart0Item3 : decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock29RowsPart0 : case4RowsForBlock29Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part0, List.all_cons, List.all_nil, case4SourceBlock29RowsPart0Item0, case4SourceBlock29RowsPart0Item1, case4SourceBlock29RowsPart0Item2, case4SourceBlock29RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart0 :
    case4RowsForBlock29Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart0Item0 (case4BoolAndTrue case4SourceBlock29KeysPart0Item1 (case4BoolAndTrue case4SourceBlock29KeysPart0Item2 (case4BoolAndTrue case4SourceBlock29KeysPart0Item3 rfl))))

theorem case4SourceBlock29RowsPart1Item0 : case4RowOk ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock29KeysPart1Item0 : decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock29RowsPart1Item1 : case4RowOk ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock29KeysPart1Item1 : decide (((29,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock29RowsPart1Item2 : case4RowOk ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock29KeysPart1Item2 : decide (((29,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock29RowsPart1Item3 : case4RowOk ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock29KeysPart1Item3 : decide (((29,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry80 case4BEntryMem80 (by decide))

theorem case4SourceBlock29RowsPart1 : case4RowsForBlock29Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part1, List.all_cons, List.all_nil, case4SourceBlock29RowsPart1Item0, case4SourceBlock29RowsPart1Item1, case4SourceBlock29RowsPart1Item2, case4SourceBlock29RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart1 :
    case4RowsForBlock29Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart1Item0 (case4BoolAndTrue case4SourceBlock29KeysPart1Item1 (case4BoolAndTrue case4SourceBlock29KeysPart1Item2 (case4BoolAndTrue case4SourceBlock29KeysPart1Item3 rfl))))

private theorem case4SourceBlock29RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry70.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry72.2))) && (((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry73.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry81.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry75.2)))) = true := by decide +kernel

theorem case4SourceBlock29RowsPart2Item0 : case4RowOk ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock29KeysPart2Item0 : decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock29RowsPart2Item1 : case4RowOk ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock29KeysPart2Item1 : decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock29RowsPart2Item2 : case4RowOk ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock29KeysPart2Item2 : decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock29RowsPart2Item3 : case4RowOk ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock29KeysPart2Item3 : decide (((29,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock29RowsPart2 : case4RowsForBlock29Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part2, List.all_cons, List.all_nil, case4SourceBlock29RowsPart2Item0, case4SourceBlock29RowsPart2Item1, case4SourceBlock29RowsPart2Item2, case4SourceBlock29RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart2 :
    case4RowsForBlock29Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart2Item0 (case4BoolAndTrue case4SourceBlock29KeysPart2Item1 (case4BoolAndTrue case4SourceBlock29KeysPart2Item2 (case4BoolAndTrue case4SourceBlock29KeysPart2Item3 rfl))))

theorem case4SourceBlock29RowsPart3Item0 : case4RowOk ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock29KeysPart3Item0 : decide (((29,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock29RowsPart3Item1 : case4RowOk ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock29KeysPart3Item1 : decide (((29,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry81 case4BEntryMem81 (by decide))

theorem case4SourceBlock29RowsPart3Item2 : case4RowOk ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock29KeysPart3Item2 : decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock29RowsPart3Item3 : case4RowOk ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock29KeysPart3Item3 : decide (((29,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock29RowsPart3 : case4RowsForBlock29Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part3, List.all_cons, List.all_nil, case4SourceBlock29RowsPart3Item0, case4SourceBlock29RowsPart3Item1, case4SourceBlock29RowsPart3Item2, case4SourceBlock29RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart3 :
    case4RowsForBlock29Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart3Item0 (case4BoolAndTrue case4SourceBlock29KeysPart3Item1 (case4BoolAndTrue case4SourceBlock29KeysPart3Item2 (case4BoolAndTrue case4SourceBlock29KeysPart3Item3 rfl))))

private theorem case4SourceBlock29RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry82.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry77.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry83.2))) && (((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry92.2)) && ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry101.2)))) = true := by decide +kernel

theorem case4SourceBlock29RowsPart4Item0 : case4RowOk ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock29KeysPart4Item0 : decide (((29,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock29RowsPart4Item1 : case4RowOk ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock29KeysPart4Item1 : decide (((29,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry82 case4BEntryMem82 (by decide))

theorem case4SourceBlock29RowsPart4Item2 : case4RowOk ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock29KeysPart4Item2 : decide (((29,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock29RowsPart4Item3 : case4RowOk ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock29KeysPart4Item3 : decide (((29,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry83 case4BEntryMem83 (by decide))

theorem case4SourceBlock29RowsPart4 : case4RowsForBlock29Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part4, List.all_cons, List.all_nil, case4SourceBlock29RowsPart4Item0, case4SourceBlock29RowsPart4Item1, case4SourceBlock29RowsPart4Item2, case4SourceBlock29RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart4 :
    case4RowsForBlock29Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart4Item0 (case4BoolAndTrue case4SourceBlock29KeysPart4Item1 (case4BoolAndTrue case4SourceBlock29KeysPart4Item2 (case4BoolAndTrue case4SourceBlock29KeysPart4Item3 rfl))))

theorem case4SourceBlock29RowsPart5Item0 : case4RowOk ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock29KeysPart5Item0 : decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock29RowsPart5Item1 : case4RowOk ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock29KeysPart5Item1 : decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock29RowsPart5Item2 : case4RowOk ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock29KeysPart5Item2 : decide (((29,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock29RowsPart5Item3 : case4RowOk ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock29RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock29KeysPart5Item3 : decide (((29,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry101 case4BEntryMem101 (by decide))

theorem case4SourceBlock29RowsPart5 : case4RowsForBlock29Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part5, List.all_cons, List.all_nil, case4SourceBlock29RowsPart5Item0, case4SourceBlock29RowsPart5Item1, case4SourceBlock29RowsPart5Item2, case4SourceBlock29RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock29KeysPart5 :
    case4RowsForBlock29Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart5Item0 (case4BoolAndTrue case4SourceBlock29KeysPart5Item1 (case4BoolAndTrue case4SourceBlock29KeysPart5Item2 (case4BoolAndTrue case4SourceBlock29KeysPart5Item3 rfl))))

private theorem case4SourceBlock29RowsPart6Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry102.2) && (sparseRow (case4LookupBlock case4BlockCache 29) case4BEntry103.2)) = true := by decide +kernel

theorem case4SourceBlock29RowsPart6Item0 : case4RowOk ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock29RowsPart6Item0_batch).1)
theorem case4SourceBlock29KeysPart6Item0 : decide (((29,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock29RowsPart6Item1 : case4RowOk ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock29RowsPart6Item0_batch).2)
theorem case4SourceBlock29KeysPart6Item1 : decide (((29,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((29,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry103 case4BEntryMem103 (by decide))

theorem case4SourceBlock29RowsPart6 : case4RowsForBlock29Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock29Part6, List.all_cons, List.all_nil, case4SourceBlock29RowsPart6Item0, case4SourceBlock29RowsPart6Item1, Bool.true_and]

theorem case4SourceBlock29KeysPart6 :
    case4RowsForBlock29Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((29,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((29,⟨1,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock29KeysPart6Item0 (case4BoolAndTrue case4SourceBlock29KeysPart6Item1 rfl))

theorem case4SourceBlock29Rows :
    case4RangeCheck case4ActualBlockRowsOK 29 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock29.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock29RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock29RowsPart0 p hp

theorem case4SourceBlock29Keys :
    case4RangeCheck case4ActualBlockKeysOK 29 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock29.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock29 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock29KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock29KeysPart0 p hp


theorem case4SourceBlock30Enum :
    case4RangeCheck case4RowBlockCheck 30 1 = true :=
  case4BoundedRows_check 30 (by decide +kernel)

private theorem case4SourceBlock30RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry5.2)) && ((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry12.2)))) = true := by decide +kernel

theorem case4SourceBlock30RowsPart0Item0 : case4RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock30KeysPart0Item0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock30RowsPart0Item1 : case4RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock30KeysPart0Item1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock30RowsPart0Item2 : case4RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock30KeysPart0Item2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock30RowsPart0Item3 : case4RowOk ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock30KeysPart0Item3 : decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock30RowsPart0 : case4RowsForBlock30Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock30Part0, List.all_cons, List.all_nil, case4SourceBlock30RowsPart0Item0, case4SourceBlock30RowsPart0Item1, case4SourceBlock30RowsPart0Item2, case4SourceBlock30RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock30KeysPart0 :
    case4RowsForBlock30Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock30KeysPart0Item0 (case4BoolAndTrue case4SourceBlock30KeysPart0Item1 (case4BoolAndTrue case4SourceBlock30KeysPart0Item2 (case4BoolAndTrue case4SourceBlock30KeysPart0Item3 rfl))))

theorem case4SourceBlock30RowsPart1Item0 : case4RowOk ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock30KeysPart1Item0 : decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock30RowsPart1Item1 : case4RowOk ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock30KeysPart1Item1 : decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry5 case4BEntryMem5 (by decide))

theorem case4SourceBlock30RowsPart1Item2 : case4RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock30KeysPart1Item2 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock30RowsPart1Item3 : case4RowOk ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock30KeysPart1Item3 : decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock30RowsPart1 : case4RowsForBlock30Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock30Part1, List.all_cons, List.all_nil, case4SourceBlock30RowsPart1Item0, case4SourceBlock30RowsPart1Item1, case4SourceBlock30RowsPart1Item2, case4SourceBlock30RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock30KeysPart1 :
    case4RowsForBlock30Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock30KeysPart1Item0 (case4BoolAndTrue case4SourceBlock30KeysPart1Item1 (case4BoolAndTrue case4SourceBlock30KeysPart1Item2 (case4BoolAndTrue case4SourceBlock30KeysPart1Item3 rfl))))

private theorem case4SourceBlock30RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry13.2) && ((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry14.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry20.2))) && (((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry21.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry36.2)) && ((sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 30) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock30RowsPart2Item0 : case4RowOk ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).1).1)
theorem case4SourceBlock30KeysPart2Item0 : decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock30RowsPart2Item1 : case4RowOk ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock30KeysPart2Item1 : decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry14 case4BEntryMem14 (by decide))

theorem case4SourceBlock30RowsPart2Item2 : case4RowOk ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock30KeysPart2Item2 : decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock30RowsPart2Item3 : case4RowOk ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock30KeysPart2Item3 : decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry21 case4BEntryMem21 (by decide))

theorem case4SourceBlock30RowsPart2 : case4RowsForBlock30Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock30Part2, List.all_cons, List.all_nil, case4SourceBlock30RowsPart2Item0, case4SourceBlock30RowsPart2Item1, case4SourceBlock30RowsPart2Item2, case4SourceBlock30RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock30KeysPart2 :
    case4RowsForBlock30Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock30KeysPart2Item0 (case4BoolAndTrue case4SourceBlock30KeysPart2Item1 (case4BoolAndTrue case4SourceBlock30KeysPart2Item2 (case4BoolAndTrue case4SourceBlock30KeysPart2Item3 rfl))))

theorem case4SourceBlock30RowsPart3Item0 : case4RowOk ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock30KeysPart3Item0 : decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry36 case4BEntryMem36 (by decide))

theorem case4SourceBlock30RowsPart3Item1 : case4RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock30KeysPart3Item1 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock30RowsPart3Item2 : case4RowOk ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock30RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock30KeysPart3Item2 : decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((30,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock30RowsPart3 : case4RowsForBlock30Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock30Part3, List.all_cons, List.all_nil, case4SourceBlock30RowsPart3Item0, case4SourceBlock30RowsPart3Item1, case4SourceBlock30RowsPart3Item2, Bool.true_and]

theorem case4SourceBlock30KeysPart3 :
    case4RowsForBlock30Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((30,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock30KeysPart3Item0 (case4BoolAndTrue case4SourceBlock30KeysPart3Item1 (case4BoolAndTrue case4SourceBlock30KeysPart3Item2 rfl)))

theorem case4SourceBlock30Rows :
    case4RangeCheck case4ActualBlockRowsOK 30 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock30.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock30RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock30RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock30RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock30RowsPart0 p hp

theorem case4SourceBlock30Keys :
    case4RangeCheck case4ActualBlockKeysOK 30 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock30.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock30 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock30KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock30KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock30KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock30KeysPart0 p hp


theorem case4SourceBlock31Enum :
    case4RangeCheck case4RowBlockCheck 31 1 = true :=
  case4BoundedRows_check 31 (by decide +kernel)

private theorem case4SourceBlock31RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry12.2)) && ((sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock31RowsPart0Item0 : case4RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock31KeysPart0Item0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock31RowsPart0Item1 : case4RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock31KeysPart0Item1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock31RowsPart0Item2 : case4RowOk ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock31KeysPart0Item2 : decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock31RowsPart0Item3 : case4RowOk ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock31KeysPart0Item3 : decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock31RowsPart0 : case4RowsForBlock31Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock31Part0, List.all_cons, List.all_nil, case4SourceBlock31RowsPart0Item0, case4SourceBlock31RowsPart0Item1, case4SourceBlock31RowsPart0Item2, case4SourceBlock31RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock31KeysPart0 :
    case4RowsForBlock31Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock31KeysPart0Item0 (case4BoolAndTrue case4SourceBlock31KeysPart0Item1 (case4BoolAndTrue case4SourceBlock31KeysPart0Item2 (case4BoolAndTrue case4SourceBlock31KeysPart0Item3 rfl))))

theorem case4SourceBlock31RowsPart1Item0 : case4RowOk ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock31KeysPart1Item0 : decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock31RowsPart1Item1 : case4RowOk ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock31KeysPart1Item1 : decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock31RowsPart1Item2 : case4RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock31KeysPart1Item2 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock31RowsPart1Item3 : case4RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock31RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock31KeysPart1Item3 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock31RowsPart1 : case4RowsForBlock31Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock31Part1, List.all_cons, List.all_nil, case4SourceBlock31RowsPart1Item0, case4SourceBlock31RowsPart1Item1, case4SourceBlock31RowsPart1Item2, case4SourceBlock31RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock31KeysPart1 :
    case4RowsForBlock31Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock31KeysPart1Item0 (case4BoolAndTrue case4SourceBlock31KeysPart1Item1 (case4BoolAndTrue case4SourceBlock31KeysPart1Item2 (case4BoolAndTrue case4SourceBlock31KeysPart1Item3 rfl))))

private theorem case4SourceBlock31RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 31) case4BEntry69.2)) = true := by decide +kernel

theorem case4SourceBlock31RowsPart2Item0 : case4RowOk ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock31RowsPart2Item0_batch).1)
theorem case4SourceBlock31KeysPart2Item0 : decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock31RowsPart2Item1 : case4RowOk ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock31RowsPart2Item0_batch).2)
theorem case4SourceBlock31KeysPart2Item1 : decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((31,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock31RowsPart2 : case4RowsForBlock31Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock31Part2, List.all_cons, List.all_nil, case4SourceBlock31RowsPart2Item0, case4SourceBlock31RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock31KeysPart2 :
    case4RowsForBlock31Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((31,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((31,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock31KeysPart2Item0 (case4BoolAndTrue case4SourceBlock31KeysPart2Item1 rfl))

theorem case4SourceBlock31Rows :
    case4RangeCheck case4ActualBlockRowsOK 31 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock31.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock31RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock31RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock31RowsPart0 p hp

theorem case4SourceBlock31Keys :
    case4RangeCheck case4ActualBlockKeysOK 31 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock31.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock31 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock31KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock31KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock31KeysPart0 p hp


theorem case4SourceBlock32Enum :
    case4RangeCheck case4RowBlockCheck 32 1 = true :=
  case4BoundedRows_check 32 (by decide +kernel)

private theorem case4SourceBlock32RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry63.2))) && (((sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry65.2)) && ((sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 32) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock32RowsPart0Item0 : case4RowOk ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock32KeysPart0Item0 : decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock32RowsPart0Item1 : case4RowOk ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock32KeysPart0Item1 : decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock32RowsPart0Item2 : case4RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock32KeysPart0Item2 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock32RowsPart0Item3 : case4RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock32KeysPart0Item3 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock32RowsPart0 : case4RowsForBlock32Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock32Part0, List.all_cons, List.all_nil, case4SourceBlock32RowsPart0Item0, case4SourceBlock32RowsPart0Item1, case4SourceBlock32RowsPart0Item2, case4SourceBlock32RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock32KeysPart0 :
    case4RowsForBlock32Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock32KeysPart0Item0 (case4BoolAndTrue case4SourceBlock32KeysPart0Item1 (case4BoolAndTrue case4SourceBlock32KeysPart0Item2 (case4BoolAndTrue case4SourceBlock32KeysPart0Item3 rfl))))

theorem case4SourceBlock32RowsPart1Item0 : case4RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock32KeysPart1Item0 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock32RowsPart1Item1 : case4RowOk ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock32KeysPart1Item1 : decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock32RowsPart1Item2 : case4RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock32KeysPart1Item2 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock32RowsPart1Item3 : case4RowOk ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock32RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock32KeysPart1Item3 : decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((32,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock32RowsPart1 : case4RowsForBlock32Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock32Part1, List.all_cons, List.all_nil, case4SourceBlock32RowsPart1Item0, case4SourceBlock32RowsPart1Item1, case4SourceBlock32RowsPart1Item2, case4SourceBlock32RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock32KeysPart1 :
    case4RowsForBlock32Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((32,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock32KeysPart1Item0 (case4BoolAndTrue case4SourceBlock32KeysPart1Item1 (case4BoolAndTrue case4SourceBlock32KeysPart1Item2 (case4BoolAndTrue case4SourceBlock32KeysPart1Item3 rfl))))

theorem case4SourceBlock32Rows :
    case4RangeCheck case4ActualBlockRowsOK 32 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock32.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock32RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock32RowsPart0 p hp

theorem case4SourceBlock32Keys :
    case4RangeCheck case4ActualBlockKeysOK 32 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock32.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock32 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock32KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock32KeysPart0 p hp


theorem case4SourceBlock33Enum :
    case4RangeCheck case4RowBlockCheck 33 1 = true :=
  case4BoundedRows_check 33 (by decide +kernel)

private theorem case4SourceBlock33RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry71.2)))) = true := by decide +kernel

theorem case4SourceBlock33RowsPart0Item0 : case4RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock33KeysPart0Item0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock33RowsPart0Item1 : case4RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock33KeysPart0Item1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock33RowsPart0Item2 : case4RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock33KeysPart0Item2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock33RowsPart0Item3 : case4RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock33KeysPart0Item3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock33RowsPart0 : case4RowsForBlock33Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock33Part0, List.all_cons, List.all_nil, case4SourceBlock33RowsPart0Item0, case4SourceBlock33RowsPart0Item1, case4SourceBlock33RowsPart0Item2, case4SourceBlock33RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock33KeysPart0 :
    case4RowsForBlock33Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock33KeysPart0Item0 (case4BoolAndTrue case4SourceBlock33KeysPart0Item1 (case4BoolAndTrue case4SourceBlock33KeysPart0Item2 (case4BoolAndTrue case4SourceBlock33KeysPart0Item3 rfl))))

theorem case4SourceBlock33RowsPart1Item0 : case4RowOk ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock33KeysPart1Item0 : decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock33RowsPart1Item1 : case4RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock33KeysPart1Item1 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock33RowsPart1Item2 : case4RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock33KeysPart1Item2 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock33RowsPart1Item3 : case4RowOk ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock33RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock33KeysPart1Item3 : decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock33RowsPart1 : case4RowsForBlock33Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock33Part1, List.all_cons, List.all_nil, case4SourceBlock33RowsPart1Item0, case4SourceBlock33RowsPart1Item1, case4SourceBlock33RowsPart1Item2, case4SourceBlock33RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock33KeysPart1 :
    case4RowsForBlock33Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((33,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock33KeysPart1Item0 (case4BoolAndTrue case4SourceBlock33KeysPart1Item1 (case4BoolAndTrue case4SourceBlock33KeysPart1Item2 (case4BoolAndTrue case4SourceBlock33KeysPart1Item3 rfl))))

private theorem case4SourceBlock33RowsPart2Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 33) case4BEntry74.2) = true := by decide +kernel

theorem case4SourceBlock33RowsPart2Item0 : case4RowOk ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero case4SourceBlock33RowsPart2Item0_batch)
theorem case4SourceBlock33KeysPart2Item0 : decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((33,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock33RowsPart2 : case4RowsForBlock33Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock33Part2, List.all_cons, List.all_nil, case4SourceBlock33RowsPart2Item0, Bool.true_and]

theorem case4SourceBlock33KeysPart2 :
    case4RowsForBlock33Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((33,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock33KeysPart2Item0 rfl)

theorem case4SourceBlock33Rows :
    case4RangeCheck case4ActualBlockRowsOK 33 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock33.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock33RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock33RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock33RowsPart0 p hp

theorem case4SourceBlock33Keys :
    case4RangeCheck case4ActualBlockKeysOK 33 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock33.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock33 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock33KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock33KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock33KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
