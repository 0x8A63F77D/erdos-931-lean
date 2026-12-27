module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock34Enum :
    case4RangeCheck case4RowBlockCheck 34 1 = true :=
  case4BoundedRows_check 34 (by decide +kernel)

private theorem case4SourceBlock34RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock34RowsPart0Item0 : case4RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock34KeysPart0Item0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock34RowsPart0Item1 : case4RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock34KeysPart0Item1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock34RowsPart0Item2 : case4RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock34KeysPart0Item2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock34RowsPart0Item3 : case4RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock34KeysPart0Item3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock34RowsPart0 : case4RowsForBlock34Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock34Part0, List.all_cons, List.all_nil, case4SourceBlock34RowsPart0Item0, case4SourceBlock34RowsPart0Item1, case4SourceBlock34RowsPart0Item2, case4SourceBlock34RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock34KeysPart0 :
    case4RowsForBlock34Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock34KeysPart0Item0 (case4BoolAndTrue case4SourceBlock34KeysPart0Item1 (case4BoolAndTrue case4SourceBlock34KeysPart0Item2 (case4BoolAndTrue case4SourceBlock34KeysPart0Item3 rfl))))

theorem case4SourceBlock34RowsPart1Item0 : case4RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock34KeysPart1Item0 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock34RowsPart1Item1 : case4RowOk ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock34KeysPart1Item1 : decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock34RowsPart1Item2 : case4RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock34KeysPart1Item2 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock34RowsPart1Item3 : case4RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock34KeysPart1Item3 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock34RowsPart1 : case4RowsForBlock34Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock34Part1, List.all_cons, List.all_nil, case4SourceBlock34RowsPart1Item0, case4SourceBlock34RowsPart1Item1, case4SourceBlock34RowsPart1Item2, case4SourceBlock34RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock34KeysPart1 :
    case4RowsForBlock34Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock34KeysPart1Item0 (case4BoolAndTrue case4SourceBlock34KeysPart1Item1 (case4BoolAndTrue case4SourceBlock34KeysPart1Item2 (case4BoolAndTrue case4SourceBlock34KeysPart1Item3 rfl))))

private theorem case4SourceBlock34RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry71.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry72.2)) && ((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry74.2) && ((sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry75.2) && (sparseRow (case4LookupBlock case4BlockCache 34) case4BEntry91.2)))) = true := by decide +kernel

theorem case4SourceBlock34RowsPart2Item0 : case4RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart2Item0_batch).1).1)
theorem case4SourceBlock34KeysPart2Item0 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock34RowsPart2Item1 : case4RowOk ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart2Item0_batch).1).2)
theorem case4SourceBlock34KeysPart2Item1 : decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock34RowsPart2Item2 : case4RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart2Item0_batch).2).1)
theorem case4SourceBlock34KeysPart2Item2 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock34RowsPart2Item3 : case4RowOk ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock34KeysPart2Item3 : decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock34RowsPart2 : case4RowsForBlock34Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock34Part2, List.all_cons, List.all_nil, case4SourceBlock34RowsPart2Item0, case4SourceBlock34RowsPart2Item1, case4SourceBlock34RowsPart2Item2, case4SourceBlock34RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock34KeysPart2 :
    case4RowsForBlock34Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((34,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock34KeysPart2Item0 (case4BoolAndTrue case4SourceBlock34KeysPart2Item1 (case4BoolAndTrue case4SourceBlock34KeysPart2Item2 (case4BoolAndTrue case4SourceBlock34KeysPart2Item3 rfl))))

theorem case4SourceBlock34RowsPart3Item0 : case4RowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock34RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock34KeysPart3Item0 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock34RowsPart3 : case4RowsForBlock34Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock34Part3, List.all_cons, List.all_nil, case4SourceBlock34RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock34KeysPart3 :
    case4RowsForBlock34Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock34KeysPart3Item0 rfl)

theorem case4SourceBlock34Rows :
    case4RangeCheck case4ActualBlockRowsOK 34 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock34.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock34RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock34RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock34RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock34RowsPart0 p hp

theorem case4SourceBlock34Keys :
    case4RangeCheck case4ActualBlockKeysOK 34 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock34.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock34 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock34KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock34KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock34KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock34KeysPart0 p hp


theorem case4SourceBlock35Enum :
    case4RangeCheck case4RowBlockCheck 35 1 = true :=
  case4BoundedRows_check 35 (by decide +kernel)

private theorem case4SourceBlock35RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry68.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock35RowsPart0Item0 : case4RowOk ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock35KeysPart0Item0 : decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock35RowsPart0Item1 : case4RowOk ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock35KeysPart0Item1 : decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock35RowsPart0Item2 : case4RowOk ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock35KeysPart0Item2 : decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock35RowsPart0Item3 : case4RowOk ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock35KeysPart0Item3 : decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock35RowsPart0 : case4RowsForBlock35Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock35Part0, List.all_cons, List.all_nil, case4SourceBlock35RowsPart0Item0, case4SourceBlock35RowsPart0Item1, case4SourceBlock35RowsPart0Item2, case4SourceBlock35RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock35KeysPart0 :
    case4RowsForBlock35Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock35KeysPart0Item0 (case4BoolAndTrue case4SourceBlock35KeysPart0Item1 (case4BoolAndTrue case4SourceBlock35KeysPart0Item2 (case4BoolAndTrue case4SourceBlock35KeysPart0Item3 rfl))))

theorem case4SourceBlock35RowsPart1Item0 : case4RowOk ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock35KeysPart1Item0 : decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock35RowsPart1Item1 : case4RowOk ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock35KeysPart1Item1 : decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock35RowsPart1Item2 : case4RowOk ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock35KeysPart1Item2 : decide (((35,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry68 case4BEntryMem68 (by decide))

theorem case4SourceBlock35RowsPart1Item3 : case4RowOk ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock35KeysPart1Item3 : decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock35RowsPart1 : case4RowsForBlock35Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock35Part1, List.all_cons, List.all_nil, case4SourceBlock35RowsPart1Item0, case4SourceBlock35RowsPart1Item1, case4SourceBlock35RowsPart1Item2, case4SourceBlock35RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock35KeysPart1 :
    case4RowsForBlock35Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock35KeysPart1Item0 (case4BoolAndTrue case4SourceBlock35KeysPart1Item1 (case4BoolAndTrue case4SourceBlock35KeysPart1Item2 (case4BoolAndTrue case4SourceBlock35KeysPart1Item3 rfl))))

private theorem case4SourceBlock35RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry71.2)) && ((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry73.2))) && (((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry74.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry75.2)) && ((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry76.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry77.2)))) = true := by decide +kernel

theorem case4SourceBlock35RowsPart2Item0 : case4RowOk ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock35KeysPart2Item0 : decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock35RowsPart2Item1 : case4RowOk ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock35KeysPart2Item1 : decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock35RowsPart2Item2 : case4RowOk ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock35KeysPart2Item2 : decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock35RowsPart2Item3 : case4RowOk ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock35KeysPart2Item3 : decide (((35,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry73 case4BEntryMem73 (by decide))

theorem case4SourceBlock35RowsPart2 : case4RowsForBlock35Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock35Part2, List.all_cons, List.all_nil, case4SourceBlock35RowsPart2Item0, case4SourceBlock35RowsPart2Item1, case4SourceBlock35RowsPart2Item2, case4SourceBlock35RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock35KeysPart2 :
    case4RowsForBlock35Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock35KeysPart2Item0 (case4BoolAndTrue case4SourceBlock35KeysPart2Item1 (case4BoolAndTrue case4SourceBlock35KeysPart2Item2 (case4BoolAndTrue case4SourceBlock35KeysPart2Item3 rfl))))

theorem case4SourceBlock35RowsPart3Item0 : case4RowOk ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock35KeysPart3Item0 : decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock35RowsPart3Item1 : case4RowOk ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock35KeysPart3Item1 : decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock35RowsPart3Item2 : case4RowOk ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock35KeysPart3Item2 : decide (((35,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry76 case4BEntryMem76 (by decide))

theorem case4SourceBlock35RowsPart3Item3 : case4RowOk ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock35KeysPart3Item3 : decide (((35,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry77 case4BEntryMem77 (by decide))

theorem case4SourceBlock35RowsPart3 : case4RowsForBlock35Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock35Part3, List.all_cons, List.all_nil, case4SourceBlock35RowsPart3Item0, case4SourceBlock35RowsPart3Item1, case4SourceBlock35RowsPart3Item2, case4SourceBlock35RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock35KeysPart3 :
    case4RowsForBlock35Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock35KeysPart3Item0 (case4BoolAndTrue case4SourceBlock35KeysPart3Item1 (case4BoolAndTrue case4SourceBlock35KeysPart3Item2 (case4BoolAndTrue case4SourceBlock35KeysPart3Item3 rfl))))

private theorem case4SourceBlock35RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry92.2)) && ((sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry100.2) && (sparseRow (case4LookupBlock case4BlockCache 35) case4BEntry102.2))) = true := by decide +kernel

theorem case4SourceBlock35RowsPart4Item0 : case4RowOk ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart4Item0_batch).1).1)
theorem case4SourceBlock35KeysPart4Item0 : decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock35RowsPart4Item1 : case4RowOk ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart4Item0_batch).1).2)
theorem case4SourceBlock35KeysPart4Item1 : decide (((35,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock35RowsPart4Item2 : case4RowOk ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart4Item0_batch).2).1)
theorem case4SourceBlock35KeysPart4Item2 : decide (((35,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry100 case4BEntryMem100 (by decide))

theorem case4SourceBlock35RowsPart4Item3 : case4RowOk ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock35RowsPart4Item0_batch).2).2)
theorem case4SourceBlock35KeysPart4Item3 : decide (((35,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((35,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry102 case4BEntryMem102 (by decide))

theorem case4SourceBlock35RowsPart4 : case4RowsForBlock35Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock35Part4, List.all_cons, List.all_nil, case4SourceBlock35RowsPart4Item0, case4SourceBlock35RowsPart4Item1, case4SourceBlock35RowsPart4Item2, case4SourceBlock35RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock35KeysPart4 :
    case4RowsForBlock35Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((35,⟨1,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock35KeysPart4Item0 (case4BoolAndTrue case4SourceBlock35KeysPart4Item1 (case4BoolAndTrue case4SourceBlock35KeysPart4Item2 (case4BoolAndTrue case4SourceBlock35KeysPart4Item3 rfl))))

theorem case4SourceBlock35Rows :
    case4RangeCheck case4ActualBlockRowsOK 35 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock35.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock35RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock35RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock35RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock35RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock35RowsPart0 p hp

theorem case4SourceBlock35Keys :
    case4RangeCheck case4ActualBlockKeysOK 35 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock35.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock35 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock35KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock35KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock35KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock35KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock35KeysPart0 p hp


theorem case4SourceBlock36Enum :
    case4RangeCheck case4RowBlockCheck 36 1 = true :=
  case4BoundedRows_check 36 (by decide +kernel)

private theorem case4SourceBlock36RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry1.2)) && ((sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry2.2) && (sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry3.2))) && (((sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry4.2) && (sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry11.2)) && ((sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry12.2) && (sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry13.2)))) = true := by decide +kernel

theorem case4SourceBlock36RowsPart0Item0 : case4RowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock36KeysPart0Item0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock36RowsPart0Item1 : case4RowOk ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock36KeysPart0Item1 : decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock36RowsPart0Item2 : case4RowOk ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock36KeysPart0Item2 : decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock36RowsPart0Item3 : case4RowOk ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock36KeysPart0Item3 : decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock36RowsPart0 : case4RowsForBlock36Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock36Part0, List.all_cons, List.all_nil, case4SourceBlock36RowsPart0Item0, case4SourceBlock36RowsPart0Item1, case4SourceBlock36RowsPart0Item2, case4SourceBlock36RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock36KeysPart0 :
    case4RowsForBlock36Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock36KeysPart0Item0 (case4BoolAndTrue case4SourceBlock36KeysPart0Item1 (case4BoolAndTrue case4SourceBlock36KeysPart0Item2 (case4BoolAndTrue case4SourceBlock36KeysPart0Item3 rfl))))

theorem case4SourceBlock36RowsPart1Item0 : case4RowOk ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock36KeysPart1Item0 : decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry4 case4BEntryMem4 (by decide))

theorem case4SourceBlock36RowsPart1Item1 : case4RowOk ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock36KeysPart1Item1 : decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock36RowsPart1Item2 : case4RowOk ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock36KeysPart1Item2 : decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock36RowsPart1Item3 : case4RowOk ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock36RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock36KeysPart1Item3 : decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry13 case4BEntryMem13 (by decide))

theorem case4SourceBlock36RowsPart1 : case4RowsForBlock36Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock36Part1, List.all_cons, List.all_nil, case4SourceBlock36RowsPart1Item0, case4SourceBlock36RowsPart1Item1, case4SourceBlock36RowsPart1Item2, case4SourceBlock36RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock36KeysPart1 :
    case4RowsForBlock36Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock36KeysPart1Item0 (case4BoolAndTrue case4SourceBlock36KeysPart1Item1 (case4BoolAndTrue case4SourceBlock36KeysPart1Item2 (case4BoolAndTrue case4SourceBlock36KeysPart1Item3 rfl))))

private theorem case4SourceBlock36RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry20.2) && (sparseRow (case4LookupBlock case4BlockCache 36) case4BEntry62.2)) = true := by decide +kernel

theorem case4SourceBlock36RowsPart2Item0 : case4RowOk ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock36RowsPart2Item0_batch).1)
theorem case4SourceBlock36KeysPart2Item0 : decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry20 case4BEntryMem20 (by decide))

theorem case4SourceBlock36RowsPart2Item1 : case4RowOk ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock36RowsPart2Item0_batch).2)
theorem case4SourceBlock36KeysPart2Item1 : decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((36,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock36RowsPart2 : case4RowsForBlock36Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock36Part2, List.all_cons, List.all_nil, case4SourceBlock36RowsPart2Item0, case4SourceBlock36RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock36KeysPart2 :
    case4RowsForBlock36Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((36,⟨1,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((36,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock36KeysPart2Item0 (case4BoolAndTrue case4SourceBlock36KeysPart2Item1 rfl))

theorem case4SourceBlock36Rows :
    case4RangeCheck case4ActualBlockRowsOK 36 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock36.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock36RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock36RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock36RowsPart0 p hp

theorem case4SourceBlock36Keys :
    case4RangeCheck case4ActualBlockKeysOK 36 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock36.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock36 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock36KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock36KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock36KeysPart0 p hp


theorem case4SourceBlock37Enum :
    case4RangeCheck case4RowBlockCheck 37 1 = true :=
  case4BoundedRows_check 37 (by decide +kernel)

private theorem case4SourceBlock37RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry0.2) && ((sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry1.2) && (sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry2.2))) && ((sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry11.2) && ((sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 37) case4BEntry63.2)))) = true := by decide +kernel

theorem case4SourceBlock37RowsPart0Item0 : case4RowOk ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).1).1)
theorem case4SourceBlock37KeysPart0Item0 : decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock37RowsPart0Item1 : case4RowOk ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock37KeysPart0Item1 : decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock37RowsPart0Item2 : case4RowOk ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock37KeysPart0Item2 : decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock37RowsPart0Item3 : case4RowOk ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).2).1)
theorem case4SourceBlock37KeysPart0Item3 : decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock37RowsPart0 : case4RowsForBlock37Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock37Part0, List.all_cons, List.all_nil, case4SourceBlock37RowsPart0Item0, case4SourceBlock37RowsPart0Item1, case4SourceBlock37RowsPart0Item2, case4SourceBlock37RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock37KeysPart0 :
    case4RowsForBlock37Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((37,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock37KeysPart0Item0 (case4BoolAndTrue case4SourceBlock37KeysPart0Item1 (case4BoolAndTrue case4SourceBlock37KeysPart0Item2 (case4BoolAndTrue case4SourceBlock37KeysPart0Item3 rfl))))

theorem case4SourceBlock37RowsPart1Item0 : case4RowOk ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock37KeysPart1Item0 : decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock37RowsPart1Item1 : case4RowOk ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock37RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock37KeysPart1Item1 : decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((37,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock37RowsPart1 : case4RowsForBlock37Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock37Part1, List.all_cons, List.all_nil, case4SourceBlock37RowsPart1Item0, case4SourceBlock37RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock37KeysPart1 :
    case4RowsForBlock37Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((37,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((37,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock37KeysPart1Item0 (case4BoolAndTrue case4SourceBlock37KeysPart1Item1 rfl))

theorem case4SourceBlock37Rows :
    case4RangeCheck case4ActualBlockRowsOK 37 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock37.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock37 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock37RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock37RowsPart0 p hp

theorem case4SourceBlock37Keys :
    case4RangeCheck case4ActualBlockKeysOK 37 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock37.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock37 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock37KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock37KeysPart0 p hp


theorem case4SourceBlock38Enum :
    case4RangeCheck case4RowBlockCheck 38 1 = true :=
  case4BoundedRows_check 38 (by decide +kernel)

private theorem case4SourceBlock38RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 38) case4BEntry0.2) && (sparseRow (case4LookupBlock case4BlockCache 38) case4BEntry62.2)) && ((sparseRow (case4LookupBlock case4BlockCache 38) case4BEntry63.2) && ((sparseRow (case4LookupBlock case4BlockCache 38) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 38) case4BEntry69.2)))) = true := by decide +kernel

theorem case4SourceBlock38RowsPart0Item0 : case4RowOk ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock38RowsPart0Item0_batch).1).1)
theorem case4SourceBlock38KeysPart0Item0 : decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock38RowsPart0Item1 : case4RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock38RowsPart0Item0_batch).1).2)
theorem case4SourceBlock38KeysPart0Item1 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock38RowsPart0Item2 : case4RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock38RowsPart0Item0_batch).2).1)
theorem case4SourceBlock38KeysPart0Item2 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock38RowsPart0Item3 : case4RowOk ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock38RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock38KeysPart0Item3 : decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((38,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock38RowsPart0 : case4RowsForBlock38Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock38Part0, List.all_cons, List.all_nil, case4SourceBlock38RowsPart0Item0, case4SourceBlock38RowsPart0Item1, case4SourceBlock38RowsPart0Item2, case4SourceBlock38RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock38KeysPart0 :
    case4RowsForBlock38Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((38,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock38KeysPart0Item0 (case4BoolAndTrue case4SourceBlock38KeysPart0Item1 (case4BoolAndTrue case4SourceBlock38KeysPart0Item2 (case4BoolAndTrue case4SourceBlock38KeysPart0Item3 rfl))))

theorem case4SourceBlock38RowsPart1Item0 : case4RowOk ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock38RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock38KeysPart1Item0 : decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((38,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock38RowsPart1 : case4RowsForBlock38Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock38Part1, List.all_cons, List.all_nil, case4SourceBlock38RowsPart1Item0, Bool.true_and]

theorem case4SourceBlock38KeysPart1 :
    case4RowsForBlock38Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((38,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock38KeysPart1Item0 rfl)

theorem case4SourceBlock38Rows :
    case4RangeCheck case4ActualBlockRowsOK 38 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock38.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock38 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock38RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock38RowsPart0 p hp

theorem case4SourceBlock38Keys :
    case4RangeCheck case4ActualBlockKeysOK 38 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock38.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock38 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock38KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock38KeysPart0 p hp


theorem case4SourceBlock39Enum :
    case4RangeCheck case4RowBlockCheck 39 1 = true :=
  case4BoundedRows_check 39 (by decide +kernel)

private theorem case4SourceBlock39RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry62.2) && ((sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry64.2))) && ((sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry65.2) && ((sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 39) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock39RowsPart0Item0 : case4RowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).1).1)
theorem case4SourceBlock39KeysPart0Item0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock39RowsPart0Item1 : case4RowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock39KeysPart0Item1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock39RowsPart0Item2 : case4RowOk ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock39KeysPart0Item2 : decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock39RowsPart0Item3 : case4RowOk ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).2).1)
theorem case4SourceBlock39KeysPart0Item3 : decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock39RowsPart0 : case4RowsForBlock39Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock39Part0, List.all_cons, List.all_nil, case4SourceBlock39RowsPart0Item0, case4SourceBlock39RowsPart0Item1, case4SourceBlock39RowsPart0Item2, case4SourceBlock39RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock39KeysPart0 :
    case4RowsForBlock39Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock39KeysPart0Item0 (case4BoolAndTrue case4SourceBlock39KeysPart0Item1 (case4BoolAndTrue case4SourceBlock39KeysPart0Item2 (case4BoolAndTrue case4SourceBlock39KeysPart0Item3 rfl))))

theorem case4SourceBlock39RowsPart1Item0 : case4RowOk ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock39KeysPart1Item0 : decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock39RowsPart1Item1 : case4RowOk ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock39RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock39KeysPart1Item1 : decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((39,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock39RowsPart1 : case4RowsForBlock39Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock39Part1, List.all_cons, List.all_nil, case4SourceBlock39RowsPart1Item0, case4SourceBlock39RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock39KeysPart1 :
    case4RowsForBlock39Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((39,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((39,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock39KeysPart1Item0 (case4BoolAndTrue case4SourceBlock39KeysPart1Item1 rfl))

theorem case4SourceBlock39Rows :
    case4RangeCheck case4ActualBlockRowsOK 39 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock39.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock39RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock39RowsPart0 p hp

theorem case4SourceBlock39Keys :
    case4RangeCheck case4ActualBlockKeysOK 39 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock39.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock39 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock39KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock39KeysPart0 p hp


theorem case4SourceBlock40Enum :
    case4RangeCheck case4RowBlockCheck 40 1 = true :=
  case4BoundedRows_check 40 (by decide +kernel)

private theorem case4SourceBlock40RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry69.2)) && ((sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry70.2) && (sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry71.2)))) = true := by decide +kernel

theorem case4SourceBlock40RowsPart0Item0 : case4RowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock40KeysPart0Item0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock40RowsPart0Item1 : case4RowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock40KeysPart0Item1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock40RowsPart0Item2 : case4RowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock40KeysPart0Item2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock40RowsPart0Item3 : case4RowOk ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock40KeysPart0Item3 : decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock40RowsPart0 : case4RowsForBlock40Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock40Part0, List.all_cons, List.all_nil, case4SourceBlock40RowsPart0Item0, case4SourceBlock40RowsPart0Item1, case4SourceBlock40RowsPart0Item2, case4SourceBlock40RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock40KeysPart0 :
    case4RowsForBlock40Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock40KeysPart0Item0 (case4BoolAndTrue case4SourceBlock40KeysPart0Item1 (case4BoolAndTrue case4SourceBlock40KeysPart0Item2 (case4BoolAndTrue case4SourceBlock40KeysPart0Item3 rfl))))

theorem case4SourceBlock40RowsPart1Item0 : case4RowOk ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock40KeysPart1Item0 : decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock40RowsPart1Item1 : case4RowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock40KeysPart1Item1 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock40RowsPart1Item2 : case4RowOk ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock40KeysPart1Item2 : decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock40RowsPart1Item3 : case4RowOk ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock40RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock40KeysPart1Item3 : decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock40RowsPart1 : case4RowsForBlock40Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock40Part1, List.all_cons, List.all_nil, case4SourceBlock40RowsPart1Item0, case4SourceBlock40RowsPart1Item1, case4SourceBlock40RowsPart1Item2, case4SourceBlock40RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock40KeysPart1 :
    case4RowsForBlock40Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((40,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock40KeysPart1Item0 (case4BoolAndTrue case4SourceBlock40KeysPart1Item1 (case4BoolAndTrue case4SourceBlock40KeysPart1Item2 (case4BoolAndTrue case4SourceBlock40KeysPart1Item3 rfl))))

private theorem case4SourceBlock40RowsPart2Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 40) case4BEntry74.2) = true := by decide +kernel

theorem case4SourceBlock40RowsPart2Item0 : case4RowOk ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero case4SourceBlock40RowsPart2Item0_batch)
theorem case4SourceBlock40KeysPart2Item0 : decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((40,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock40RowsPart2 : case4RowsForBlock40Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock40Part2, List.all_cons, List.all_nil, case4SourceBlock40RowsPart2Item0, Bool.true_and]

theorem case4SourceBlock40KeysPart2 :
    case4RowsForBlock40Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((40,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock40KeysPart2Item0 rfl)

theorem case4SourceBlock40Rows :
    case4RangeCheck case4ActualBlockRowsOK 40 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock40.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock40RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock40RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock40RowsPart0 p hp

theorem case4SourceBlock40Keys :
    case4RangeCheck case4ActualBlockKeysOK 40 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock40.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock40 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock40KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock40KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock40KeysPart0 p hp


theorem case4SourceBlock41Enum :
    case4RangeCheck case4RowBlockCheck 41 1 = true :=
  case4BoundedRows_check 41 (by decide +kernel)

private theorem case4SourceBlock41RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry65.2))) && (((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry66.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry67.2)) && ((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock41RowsPart0Item0 : case4RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock41KeysPart0Item0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock41RowsPart0Item1 : case4RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock41KeysPart0Item1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock41RowsPart0Item2 : case4RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock41KeysPart0Item2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock41RowsPart0Item3 : case4RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock41KeysPart0Item3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock41RowsPart0 : case4RowsForBlock41Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock41Part0, List.all_cons, List.all_nil, case4SourceBlock41RowsPart0Item0, case4SourceBlock41RowsPart0Item1, case4SourceBlock41RowsPart0Item2, case4SourceBlock41RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock41KeysPart0 :
    case4RowsForBlock41Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock41KeysPart0Item0 (case4BoolAndTrue case4SourceBlock41KeysPart0Item1 (case4BoolAndTrue case4SourceBlock41KeysPart0Item2 (case4BoolAndTrue case4SourceBlock41KeysPart0Item3 rfl))))

theorem case4SourceBlock41RowsPart1Item0 : case4RowOk ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock41KeysPart1Item0 : decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry66 case4BEntryMem66 (by decide))

theorem case4SourceBlock41RowsPart1Item1 : case4RowOk ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock41KeysPart1Item1 : decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry67 case4BEntryMem67 (by decide))

theorem case4SourceBlock41RowsPart1Item2 : case4RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock41KeysPart1Item2 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock41RowsPart1Item3 : case4RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock41KeysPart1Item3 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock41RowsPart1 : case4RowsForBlock41Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock41Part1, List.all_cons, List.all_nil, case4SourceBlock41RowsPart1Item0, case4SourceBlock41RowsPart1Item1, case4SourceBlock41RowsPart1Item2, case4SourceBlock41RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock41KeysPart1 :
    case4RowsForBlock41Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock41KeysPart1Item0 (case4BoolAndTrue case4SourceBlock41KeysPart1Item1 (case4BoolAndTrue case4SourceBlock41KeysPart1Item2 (case4BoolAndTrue case4SourceBlock41KeysPart1Item3 rfl))))

private theorem case4SourceBlock41RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry71.2) && ((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry72.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry74.2))) && ((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry75.2) && ((sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry91.2) && (sparseRow (case4LookupBlock case4BlockCache 41) case4BEntry92.2)))) = true := by decide +kernel

theorem case4SourceBlock41RowsPart2Item0 : case4RowOk ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).1).1)
theorem case4SourceBlock41KeysPart2Item0 : decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry71 case4BEntryMem71 (by decide))

theorem case4SourceBlock41RowsPart2Item1 : case4RowOk ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock41KeysPart2Item1 : decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry72 case4BEntryMem72 (by decide))

theorem case4SourceBlock41RowsPart2Item2 : case4RowOk ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock41KeysPart2Item2 : decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry74 case4BEntryMem74 (by decide))

theorem case4SourceBlock41RowsPart2Item3 : case4RowOk ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).2).1)
theorem case4SourceBlock41KeysPart2Item3 : decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry75 case4BEntryMem75 (by decide))

theorem case4SourceBlock41RowsPart2 : case4RowsForBlock41Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock41Part2, List.all_cons, List.all_nil, case4SourceBlock41RowsPart2Item0, case4SourceBlock41RowsPart2Item1, case4SourceBlock41RowsPart2Item2, case4SourceBlock41RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock41KeysPart2 :
    case4RowsForBlock41Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock41KeysPart2Item0 (case4BoolAndTrue case4SourceBlock41KeysPart2Item1 (case4BoolAndTrue case4SourceBlock41KeysPart2Item2 (case4BoolAndTrue case4SourceBlock41KeysPart2Item3 rfl))))

theorem case4SourceBlock41RowsPart3Item0 : case4RowOk ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock41KeysPart3Item0 : decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry91 case4BEntryMem91 (by decide))

theorem case4SourceBlock41RowsPart3Item1 : case4RowOk ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock41RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock41KeysPart3Item1 : decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((41,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry92 case4BEntryMem92 (by decide))

theorem case4SourceBlock41RowsPart3 : case4RowsForBlock41Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock41Part3, List.all_cons, List.all_nil, case4SourceBlock41RowsPart3Item0, case4SourceBlock41RowsPart3Item1, Bool.true_and]

theorem case4SourceBlock41KeysPart3 :
    case4RowsForBlock41Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((41,⟨1,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((41,⟨1,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock41KeysPart3Item0 (case4BoolAndTrue case4SourceBlock41KeysPart3Item1 rfl))

theorem case4SourceBlock41Rows :
    case4RangeCheck case4ActualBlockRowsOK 41 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock41.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock41RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock41RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock41RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock41RowsPart0 p hp

theorem case4SourceBlock41Keys :
    case4RangeCheck case4ActualBlockKeysOK 41 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock41.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock41 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock41KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock41KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock41KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock41KeysPart0 p hp


theorem case4SourceBlock42Enum :
    case4RangeCheck case4RowBlockCheck 42 1 = true :=
  case4BoundedRows_check 42 (by decide +kernel)

private theorem case4SourceBlock42RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry0.2) && ((sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry1.2) && (sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry2.2))) && ((sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry3.2) && ((sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry11.2) && (sparseRow (case4LookupBlock case4BlockCache 42) case4BEntry12.2)))) = true := by decide +kernel

theorem case4SourceBlock42RowsPart0Item0 : case4RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).1).1)
theorem case4SourceBlock42KeysPart0Item0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock42RowsPart0Item1 : case4RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock42KeysPart0Item1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock42RowsPart0Item2 : case4RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock42KeysPart0Item2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry2 case4BEntryMem2 (by decide))

theorem case4SourceBlock42RowsPart0Item3 : case4RowOk ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).2).1)
theorem case4SourceBlock42KeysPart0Item3 : decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry3 case4BEntryMem3 (by decide))

theorem case4SourceBlock42RowsPart0 : case4RowsForBlock42Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock42Part0, List.all_cons, List.all_nil, case4SourceBlock42RowsPart0Item0, case4SourceBlock42RowsPart0Item1, case4SourceBlock42RowsPart0Item2, case4SourceBlock42RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock42KeysPart0 :
    case4RowsForBlock42Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock42KeysPart0Item0 (case4BoolAndTrue case4SourceBlock42KeysPart0Item1 (case4BoolAndTrue case4SourceBlock42KeysPart0Item2 (case4BoolAndTrue case4SourceBlock42KeysPart0Item3 rfl))))

theorem case4SourceBlock42RowsPart1Item0 : case4RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock42KeysPart1Item0 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry11 case4BEntryMem11 (by decide))

theorem case4SourceBlock42RowsPart1Item1 : case4RowOk ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock42RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock42KeysPart1Item1 : decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry12 case4BEntryMem12 (by decide))

theorem case4SourceBlock42RowsPart1 : case4RowsForBlock42Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock42Part1, List.all_cons, List.all_nil, case4SourceBlock42RowsPart1Item0, case4SourceBlock42RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock42KeysPart1 :
    case4RowsForBlock42Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock42KeysPart1Item0 (case4BoolAndTrue case4SourceBlock42KeysPart1Item1 rfl))

theorem case4SourceBlock42Rows :
    case4RangeCheck case4ActualBlockRowsOK 42 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock42.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock42RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock42RowsPart0 p hp

theorem case4SourceBlock42Keys :
    case4RangeCheck case4ActualBlockKeysOK 42 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock42.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock42 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock42KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock42KeysPart0 p hp


theorem case4SourceBlock43Enum :
    case4RangeCheck case4RowBlockCheck 43 1 = true :=
  case4BoundedRows_check 43 (by decide +kernel)

private theorem case4SourceBlock43RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 43) case4BEntry0.2) && ((sparseRow (case4LookupBlock case4BlockCache 43) case4BEntry1.2) && (sparseRow (case4LookupBlock case4BlockCache 43) case4BEntry62.2))) = true := by decide +kernel

theorem case4SourceBlock43RowsPart0Item0 : case4RowOk ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock43RowsPart0Item0_batch).1)
theorem case4SourceBlock43KeysPart0Item0 : decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry0 case4BEntryMem0 (by decide))

theorem case4SourceBlock43RowsPart0Item1 : case4RowOk ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock43RowsPart0Item0_batch).2).1)
theorem case4SourceBlock43KeysPart0Item1 : decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry1 case4BEntryMem1 (by decide))

theorem case4SourceBlock43RowsPart0Item2 : case4RowOk ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock43RowsPart0Item0_batch).2).2)
theorem case4SourceBlock43KeysPart0Item2 : decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((43,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock43RowsPart0 : case4RowsForBlock43Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock43Part0, List.all_cons, List.all_nil, case4SourceBlock43RowsPart0Item0, case4SourceBlock43RowsPart0Item1, case4SourceBlock43RowsPart0Item2, Bool.true_and]

theorem case4SourceBlock43KeysPart0 :
    case4RowsForBlock43Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((43,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock43KeysPart0Item0 (case4BoolAndTrue case4SourceBlock43KeysPart0Item1 (case4BoolAndTrue case4SourceBlock43KeysPart0Item2 rfl)))

theorem case4SourceBlock43Rows :
    case4RangeCheck case4ActualBlockRowsOK 43 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock43.all case4RowOk) = true
  exact case4SourceBlock43RowsPart0

theorem case4SourceBlock43Keys :
    case4RangeCheck case4ActualBlockKeysOK 43 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock43.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock43KeysPart0


theorem case4SourceBlock44Enum :
    case4RangeCheck case4RowBlockCheck 44 1 = true :=
  case4BoundedRows_check 44 (by decide +kernel)

private theorem case4SourceBlock44RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 44) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 44) case4BEntry63.2)) = true := by decide +kernel

theorem case4SourceBlock44RowsPart0Item0 : case4RowOk ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock44RowsPart0Item0_batch).1)
theorem case4SourceBlock44KeysPart0Item0 : decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock44RowsPart0Item1 : case4RowOk ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock44RowsPart0Item0_batch).2)
theorem case4SourceBlock44KeysPart0Item1 : decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((44,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock44RowsPart0 : case4RowsForBlock44Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock44Part0, List.all_cons, List.all_nil, case4SourceBlock44RowsPart0Item0, case4SourceBlock44RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock44KeysPart0 :
    case4RowsForBlock44Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((44,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock44KeysPart0Item0 (case4BoolAndTrue case4SourceBlock44KeysPart0Item1 rfl))

theorem case4SourceBlock44Rows :
    case4RangeCheck case4ActualBlockRowsOK 44 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock44.all case4RowOk) = true
  exact case4SourceBlock44RowsPart0

theorem case4SourceBlock44Keys :
    case4RangeCheck case4ActualBlockKeysOK 44 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock44.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock44KeysPart0


theorem case4SourceBlock45Enum :
    case4RangeCheck case4RowBlockCheck 45 1 = true :=
  case4BoundedRows_check 45 (by decide +kernel)

private theorem case4SourceBlock45RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 45) case4BEntry62.2) && (sparseRow (case4LookupBlock case4BlockCache 45) case4BEntry63.2)) && ((sparseRow (case4LookupBlock case4BlockCache 45) case4BEntry64.2) && (sparseRow (case4LookupBlock case4BlockCache 45) case4BEntry69.2))) = true := by decide +kernel

theorem case4SourceBlock45RowsPart0Item0 : case4RowOk ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock45RowsPart0Item0_batch).1).1)
theorem case4SourceBlock45KeysPart0Item0 : decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock45RowsPart0Item1 : case4RowOk ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock45RowsPart0Item0_batch).1).2)
theorem case4SourceBlock45KeysPart0Item1 : decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock45RowsPart0Item2 : case4RowOk ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock45RowsPart0Item0_batch).2).1)
theorem case4SourceBlock45KeysPart0Item2 : decide (((45,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((45,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock45RowsPart0Item3 : case4RowOk ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock45RowsPart0Item0_batch).2).2)
theorem case4SourceBlock45KeysPart0Item3 : decide (((45,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((45,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock45RowsPart0 : case4RowsForBlock45Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock45Part0, List.all_cons, List.all_nil, case4SourceBlock45RowsPart0Item0, case4SourceBlock45RowsPart0Item1, case4SourceBlock45RowsPart0Item2, case4SourceBlock45RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock45KeysPart0 :
    case4RowsForBlock45Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((45,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock45KeysPart0Item0 (case4BoolAndTrue case4SourceBlock45KeysPart0Item1 (case4BoolAndTrue case4SourceBlock45KeysPart0Item2 (case4BoolAndTrue case4SourceBlock45KeysPart0Item3 rfl))))

theorem case4SourceBlock45Rows :
    case4RangeCheck case4ActualBlockRowsOK 45 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock45.all case4RowOk) = true
  exact case4SourceBlock45RowsPart0

theorem case4SourceBlock45Keys :
    case4RangeCheck case4ActualBlockKeysOK 45 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock45.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock45KeysPart0


theorem case4SourceBlock46Enum :
    case4RangeCheck case4RowBlockCheck 46 1 = true :=
  case4BoundedRows_check 46 (by decide +kernel)

private theorem case4SourceBlock46RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry62.2) && ((sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry63.2) && (sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry64.2))) && ((sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry65.2) && ((sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry69.2) && (sparseRow (case4LookupBlock case4BlockCache 46) case4BEntry70.2)))) = true := by decide +kernel

theorem case4SourceBlock46RowsPart0Item0 : case4RowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).1).1)
theorem case4SourceBlock46KeysPart0Item0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry62 case4BEntryMem62 (by decide))

theorem case4SourceBlock46RowsPart0Item1 : case4RowOk ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock46KeysPart0Item1 : decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry63 case4BEntryMem63 (by decide))

theorem case4SourceBlock46RowsPart0Item2 : case4RowOk ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock46KeysPart0Item2 : decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry64 case4BEntryMem64 (by decide))

theorem case4SourceBlock46RowsPart0Item3 : case4RowOk ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).2).1)
theorem case4SourceBlock46KeysPart0Item3 : decide (((46,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry65 case4BEntryMem65 (by decide))

theorem case4SourceBlock46RowsPart0 : case4RowsForBlock46Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock46Part0, List.all_cons, List.all_nil, case4SourceBlock46RowsPart0Item0, case4SourceBlock46RowsPart0Item1, case4SourceBlock46RowsPart0Item2, case4SourceBlock46RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock46KeysPart0 :
    case4RowsForBlock46Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock46KeysPart0Item0 (case4BoolAndTrue case4SourceBlock46KeysPart0Item1 (case4BoolAndTrue case4SourceBlock46KeysPart0Item2 (case4BoolAndTrue case4SourceBlock46KeysPart0Item3 rfl))))

theorem case4SourceBlock46RowsPart1Item0 : case4RowOk ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock46KeysPart1Item0 : decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry69 case4BEntryMem69 (by decide))

theorem case4SourceBlock46RowsPart1Item1 : case4RowOk ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock46RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock46KeysPart1Item1 : decide (((46,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((46,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry70 case4BEntryMem70 (by decide))

theorem case4SourceBlock46RowsPart1 : case4RowsForBlock46Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock46Part1, List.all_cons, List.all_nil, case4SourceBlock46RowsPart1Item0, case4SourceBlock46RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock46KeysPart1 :
    case4RowsForBlock46Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((46,⟨1,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock46KeysPart1Item0 (case4BoolAndTrue case4SourceBlock46KeysPart1Item1 rfl))

theorem case4SourceBlock46Rows :
    case4RangeCheck case4ActualBlockRowsOK 46 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock46.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock46 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock46RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock46RowsPart0 p hp

theorem case4SourceBlock46Keys :
    case4RangeCheck case4ActualBlockKeysOK 46 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock46.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock46 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock46KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock46KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
