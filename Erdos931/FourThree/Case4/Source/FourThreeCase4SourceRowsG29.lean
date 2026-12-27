module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock99Enum :
    case4RangeCheck case4RowBlockCheck 99 1 = true :=
  case4BoundedRows_check 99 (by decide +kernel)

private theorem case4SourceBlock99RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry212.2))) && (((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry213.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry214.2)) && ((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry215.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock99RowsPart0Item0 : case4RowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock99KeysPart0Item0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock99RowsPart0Item1 : case4RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock99KeysPart0Item1 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock99RowsPart0Item2 : case4RowOk ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock99KeysPart0Item2 : decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock99RowsPart0Item3 : case4RowOk ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock99KeysPart0Item3 : decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock99RowsPart0 : case4RowsForBlock99Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock99Part0, List.all_cons, List.all_nil, case4SourceBlock99RowsPart0Item0, case4SourceBlock99RowsPart0Item1, case4SourceBlock99RowsPart0Item2, case4SourceBlock99RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock99KeysPart0 :
    case4RowsForBlock99Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock99KeysPart0Item0 (case4BoolAndTrue case4SourceBlock99KeysPart0Item1 (case4BoolAndTrue case4SourceBlock99KeysPart0Item2 (case4BoolAndTrue case4SourceBlock99KeysPart0Item3 rfl))))

theorem case4SourceBlock99RowsPart1Item0 : case4RowOk ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock99KeysPart1Item0 : decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock99RowsPart1Item1 : case4RowOk ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock99KeysPart1Item1 : decide (((99,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock99RowsPart1Item2 : case4RowOk ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock99KeysPart1Item2 : decide (((99,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock99RowsPart1Item3 : case4RowOk ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock99KeysPart1Item3 : decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock99RowsPart1 : case4RowsForBlock99Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock99Part1, List.all_cons, List.all_nil, case4SourceBlock99RowsPart1Item0, case4SourceBlock99RowsPart1Item1, case4SourceBlock99RowsPart1Item2, case4SourceBlock99RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock99KeysPart1 :
    case4RowsForBlock99Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock99KeysPart1Item0 (case4BoolAndTrue case4SourceBlock99KeysPart1Item1 (case4BoolAndTrue case4SourceBlock99KeysPart1Item2 (case4BoolAndTrue case4SourceBlock99KeysPart1Item3 rfl))))

private theorem case4SourceBlock99RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry220.2) && ((sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 99) case4BEntry223.2)))) = true := by decide +kernel

theorem case4SourceBlock99RowsPart2Item0 : case4RowOk ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart2Item0_batch).1).1)
theorem case4SourceBlock99KeysPart2Item0 : decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock99RowsPart2Item1 : case4RowOk ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart2Item0_batch).1).2)
theorem case4SourceBlock99KeysPart2Item1 : decide (((99,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock99RowsPart2Item2 : case4RowOk ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart2Item0_batch).2).1)
theorem case4SourceBlock99KeysPart2Item2 : decide (((99,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock99RowsPart2Item3 : case4RowOk ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock99KeysPart2Item3 : decide (((99,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock99RowsPart2 : case4RowsForBlock99Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock99Part2, List.all_cons, List.all_nil, case4SourceBlock99RowsPart2Item0, case4SourceBlock99RowsPart2Item1, case4SourceBlock99RowsPart2Item2, case4SourceBlock99RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock99KeysPart2 :
    case4RowsForBlock99Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock99KeysPart2Item0 (case4BoolAndTrue case4SourceBlock99KeysPart2Item1 (case4BoolAndTrue case4SourceBlock99KeysPart2Item2 (case4BoolAndTrue case4SourceBlock99KeysPart2Item3 rfl))))

theorem case4SourceBlock99RowsPart3Item0 : case4RowOk ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock99RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock99KeysPart3Item0 : decide (((99,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((99,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock99RowsPart3 : case4RowsForBlock99Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock99Part3, List.all_cons, List.all_nil, case4SourceBlock99RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock99KeysPart3 :
    case4RowsForBlock99Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock99KeysPart3Item0 rfl)

theorem case4SourceBlock99Rows :
    case4RangeCheck case4ActualBlockRowsOK 99 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock99.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock99RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock99RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock99RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock99RowsPart0 p hp

theorem case4SourceBlock99Keys :
    case4RangeCheck case4ActualBlockKeysOK 99 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock99.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock99KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock99KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock99KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock99KeysPart0 p hp


theorem case4SourceBlock100Enum :
    case4RangeCheck case4RowBlockCheck 100 1 = true :=
  case4BoundedRows_check 100 (by decide +kernel)

private theorem case4SourceBlock100RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock100RowsPart0Item0 : case4RowOk ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock100KeysPart0Item0 : decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock100RowsPart0Item1 : case4RowOk ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock100KeysPart0Item1 : decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock100RowsPart0Item2 : case4RowOk ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock100KeysPart0Item2 : decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock100RowsPart0Item3 : case4RowOk ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock100KeysPart0Item3 : decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock100RowsPart0 : case4RowsForBlock100Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock100Part0, List.all_cons, List.all_nil, case4SourceBlock100RowsPart0Item0, case4SourceBlock100RowsPart0Item1, case4SourceBlock100RowsPart0Item2, case4SourceBlock100RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock100KeysPart0 :
    case4RowsForBlock100Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock100KeysPart0Item0 (case4BoolAndTrue case4SourceBlock100KeysPart0Item1 (case4BoolAndTrue case4SourceBlock100KeysPart0Item2 (case4BoolAndTrue case4SourceBlock100KeysPart0Item3 rfl))))

theorem case4SourceBlock100RowsPart1Item0 : case4RowOk ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock100KeysPart1Item0 : decide (((100,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock100RowsPart1Item1 : case4RowOk ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock100KeysPart1Item1 : decide (((100,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock100RowsPart1Item2 : case4RowOk ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock100KeysPart1Item2 : decide (((100,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock100RowsPart1Item3 : case4RowOk ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock100KeysPart1Item3 : decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock100RowsPart1 : case4RowsForBlock100Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock100Part1, List.all_cons, List.all_nil, case4SourceBlock100RowsPart1Item0, case4SourceBlock100RowsPart1Item1, case4SourceBlock100RowsPart1Item2, case4SourceBlock100RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock100KeysPart1 :
    case4RowsForBlock100Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock100KeysPart1Item0 (case4BoolAndTrue case4SourceBlock100KeysPart1Item1 (case4BoolAndTrue case4SourceBlock100KeysPart1Item2 (case4BoolAndTrue case4SourceBlock100KeysPart1Item3 rfl))))

private theorem case4SourceBlock100RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry221.2))) && (((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry223.2)) && ((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry225.2)))) = true := by decide +kernel

theorem case4SourceBlock100RowsPart2Item0 : case4RowOk ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock100KeysPart2Item0 : decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock100RowsPart2Item1 : case4RowOk ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock100KeysPart2Item1 : decide (((100,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock100RowsPart2Item2 : case4RowOk ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock100KeysPart2Item2 : decide (((100,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock100RowsPart2Item3 : case4RowOk ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock100KeysPart2Item3 : decide (((100,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock100RowsPart2 : case4RowsForBlock100Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock100Part2, List.all_cons, List.all_nil, case4SourceBlock100RowsPart2Item0, case4SourceBlock100RowsPart2Item1, case4SourceBlock100RowsPart2Item2, case4SourceBlock100RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock100KeysPart2 :
    case4RowsForBlock100Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock100KeysPart2Item0 (case4BoolAndTrue case4SourceBlock100KeysPart2Item1 (case4BoolAndTrue case4SourceBlock100KeysPart2Item2 (case4BoolAndTrue case4SourceBlock100KeysPart2Item3 rfl))))

theorem case4SourceBlock100RowsPart3Item0 : case4RowOk ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock100KeysPart3Item0 : decide (((100,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock100RowsPart3Item1 : case4RowOk ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock100KeysPart3Item1 : decide (((100,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock100RowsPart3Item2 : case4RowOk ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock100KeysPart3Item2 : decide (((100,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock100RowsPart3Item3 : case4RowOk ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock100RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock100KeysPart3Item3 : decide (((100,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock100RowsPart3 : case4RowsForBlock100Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock100Part3, List.all_cons, List.all_nil, case4SourceBlock100RowsPart3Item0, case4SourceBlock100RowsPart3Item1, case4SourceBlock100RowsPart3Item2, case4SourceBlock100RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock100KeysPart3 :
    case4RowsForBlock100Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock100KeysPart3Item0 (case4BoolAndTrue case4SourceBlock100KeysPart3Item1 (case4BoolAndTrue case4SourceBlock100KeysPart3Item2 (case4BoolAndTrue case4SourceBlock100KeysPart3Item3 rfl))))

private theorem case4SourceBlock100RowsPart4Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 100) case4BEntry240.2)) = true := by decide +kernel

theorem case4SourceBlock100RowsPart4Item0 : case4RowOk ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock100RowsPart4Item0_batch).1)
theorem case4SourceBlock100KeysPart4Item0 : decide (((100,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock100RowsPart4Item1 : case4RowOk ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock100RowsPart4Item0_batch).2)
theorem case4SourceBlock100KeysPart4Item1 : decide (((100,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((100,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock100RowsPart4 : case4RowsForBlock100Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock100Part4, List.all_cons, List.all_nil, case4SourceBlock100RowsPart4Item0, case4SourceBlock100RowsPart4Item1, Bool.true_and]

theorem case4SourceBlock100KeysPart4 :
    case4RowsForBlock100Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((100,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock100KeysPart4Item0 (case4BoolAndTrue case4SourceBlock100KeysPart4Item1 rfl))

theorem case4SourceBlock100Rows :
    case4RangeCheck case4ActualBlockRowsOK 100 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock100.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock100RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock100RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock100RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock100RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock100RowsPart0 p hp

theorem case4SourceBlock100Keys :
    case4RangeCheck case4ActualBlockKeysOK 100 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock100.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock100KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock100KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock100KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock100KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock100KeysPart0 p hp


theorem case4SourceBlock101Enum :
    case4RangeCheck case4RowBlockCheck 101 1 = true :=
  case4BoundedRows_check 101 (by decide +kernel)

private theorem case4SourceBlock101RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry228.2)))) = true := by decide +kernel

theorem case4SourceBlock101RowsPart0Item0 : case4RowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock101KeysPart0Item0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock101RowsPart0Item1 : case4RowOk ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock101KeysPart0Item1 : decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock101RowsPart0Item2 : case4RowOk ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock101KeysPart0Item2 : decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock101RowsPart0Item3 : case4RowOk ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock101KeysPart0Item3 : decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock101RowsPart0 : case4RowsForBlock101Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part0, List.all_cons, List.all_nil, case4SourceBlock101RowsPart0Item0, case4SourceBlock101RowsPart0Item1, case4SourceBlock101RowsPart0Item2, case4SourceBlock101RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart0 :
    case4RowsForBlock101Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart0Item0 (case4BoolAndTrue case4SourceBlock101KeysPart0Item1 (case4BoolAndTrue case4SourceBlock101KeysPart0Item2 (case4BoolAndTrue case4SourceBlock101KeysPart0Item3 rfl))))

theorem case4SourceBlock101RowsPart1Item0 : case4RowOk ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock101KeysPart1Item0 : decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock101RowsPart1Item1 : case4RowOk ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock101KeysPart1Item1 : decide (((101,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock101RowsPart1Item2 : case4RowOk ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock101KeysPart1Item2 : decide (((101,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock101RowsPart1Item3 : case4RowOk ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock101KeysPart1Item3 : decide (((101,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey) case4BEntry228 case4BEntryMem228 (by decide))

theorem case4SourceBlock101RowsPart1 : case4RowsForBlock101Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part1, List.all_cons, List.all_nil, case4SourceBlock101RowsPart1Item0, case4SourceBlock101RowsPart1Item1, case4SourceBlock101RowsPart1Item2, case4SourceBlock101RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart1 :
    case4RowsForBlock101Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,7,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart1Item0 (case4BoolAndTrue case4SourceBlock101KeysPart1Item1 (case4BoolAndTrue case4SourceBlock101KeysPart1Item2 (case4BoolAndTrue case4SourceBlock101KeysPart1Item3 rfl))))

private theorem case4SourceBlock101RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry218.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry220.2))) && (((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry221.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry229.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry223.2)))) = true := by decide +kernel

theorem case4SourceBlock101RowsPart2Item0 : case4RowOk ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock101KeysPart2Item0 : decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock101RowsPart2Item1 : case4RowOk ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock101KeysPart2Item1 : decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock101RowsPart2Item2 : case4RowOk ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock101KeysPart2Item2 : decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock101RowsPart2Item3 : case4RowOk ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock101KeysPart2Item3 : decide (((101,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock101RowsPart2 : case4RowsForBlock101Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part2, List.all_cons, List.all_nil, case4SourceBlock101RowsPart2Item0, case4SourceBlock101RowsPart2Item1, case4SourceBlock101RowsPart2Item2, case4SourceBlock101RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart2 :
    case4RowsForBlock101Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart2Item0 (case4BoolAndTrue case4SourceBlock101KeysPart2Item1 (case4BoolAndTrue case4SourceBlock101KeysPart2Item2 (case4BoolAndTrue case4SourceBlock101KeysPart2Item3 rfl))))

theorem case4SourceBlock101RowsPart3Item0 : case4RowOk ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock101KeysPart3Item0 : decide (((101,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock101RowsPart3Item1 : case4RowOk ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock101KeysPart3Item1 : decide (((101,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey) case4BEntry229 case4BEntryMem229 (by decide))

theorem case4SourceBlock101RowsPart3Item2 : case4RowOk ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock101KeysPart3Item2 : decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock101RowsPart3Item3 : case4RowOk ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock101KeysPart3Item3 : decide (((101,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock101RowsPart3 : case4RowsForBlock101Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part3, List.all_cons, List.all_nil, case4SourceBlock101RowsPart3Item0, case4SourceBlock101RowsPart3Item1, case4SourceBlock101RowsPart3Item2, case4SourceBlock101RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart3 :
    case4RowsForBlock101Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,5,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart3Item0 (case4BoolAndTrue case4SourceBlock101KeysPart3Item1 (case4BoolAndTrue case4SourceBlock101KeysPart3Item2 (case4BoolAndTrue case4SourceBlock101KeysPart3Item3 rfl))))

private theorem case4SourceBlock101RowsPart4Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry230.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry225.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry231.2))) && (((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry240.2)) && ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry249.2)))) = true := by decide +kernel

theorem case4SourceBlock101RowsPart4Item0 : case4RowOk ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).1).1).1)
theorem case4SourceBlock101KeysPart4Item0 : decide (((101,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock101RowsPart4Item1 : case4RowOk ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).1).1).2)
theorem case4SourceBlock101KeysPart4Item1 : decide (((101,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey) case4BEntry230 case4BEntryMem230 (by decide))

theorem case4SourceBlock101RowsPart4Item2 : case4RowOk ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).1).2).1)
theorem case4SourceBlock101KeysPart4Item2 : decide (((101,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock101RowsPart4Item3 : case4RowOk ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).1).2).2)
theorem case4SourceBlock101KeysPart4Item3 : decide (((101,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey) case4BEntry231 case4BEntryMem231 (by decide))

theorem case4SourceBlock101RowsPart4 : case4RowsForBlock101Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part4, List.all_cons, List.all_nil, case4SourceBlock101RowsPart4Item0, case4SourceBlock101RowsPart4Item1, case4SourceBlock101RowsPart4Item2, case4SourceBlock101RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart4 :
    case4RowsForBlock101Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart4Item0 (case4BoolAndTrue case4SourceBlock101KeysPart4Item1 (case4BoolAndTrue case4SourceBlock101KeysPart4Item2 (case4BoolAndTrue case4SourceBlock101KeysPart4Item3 rfl))))

theorem case4SourceBlock101RowsPart5Item0 : case4RowOk ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).2).1).1)
theorem case4SourceBlock101KeysPart5Item0 : decide (((101,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock101RowsPart5Item1 : case4RowOk ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).2).1).2)
theorem case4SourceBlock101KeysPart5Item1 : decide (((101,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock101RowsPart5Item2 : case4RowOk ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).2).2).1)
theorem case4SourceBlock101KeysPart5Item2 : decide (((101,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock101RowsPart5Item3 : case4RowOk ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock101RowsPart4Item0_batch).2).2).2)
theorem case4SourceBlock101KeysPart5Item3 : decide (((101,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey) case4BEntry249 case4BEntryMem249 (by decide))

theorem case4SourceBlock101RowsPart5 : case4RowsForBlock101Part5.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part5, List.all_cons, List.all_nil, case4SourceBlock101RowsPart5Item0, case4SourceBlock101RowsPart5Item1, case4SourceBlock101RowsPart5Item2, case4SourceBlock101RowsPart5Item3, Bool.true_and]

theorem case4SourceBlock101KeysPart5 :
    case4RowsForBlock101Part5.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart5Item0 (case4BoolAndTrue case4SourceBlock101KeysPart5Item1 (case4BoolAndTrue case4SourceBlock101KeysPart5Item2 (case4BoolAndTrue case4SourceBlock101KeysPart5Item3 rfl))))

private theorem case4SourceBlock101RowsPart6Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry250.2) && (sparseRow (case4LookupBlock case4BlockCache 101) case4BEntry251.2)) = true := by decide +kernel

theorem case4SourceBlock101RowsPart6Item0 : case4RowOk ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock101RowsPart6Item0_batch).1)
theorem case4SourceBlock101KeysPart6Item0 : decide (((101,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock101RowsPart6Item1 : case4RowOk ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock101RowsPart6Item0_batch).2)
theorem case4SourceBlock101KeysPart6Item1 : decide (((101,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((101,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey) case4BEntry251 case4BEntryMem251 (by decide))

theorem case4SourceBlock101RowsPart6 : case4RowsForBlock101Part6.all case4RowOk = true := by
  simp only [case4RowsForBlock101Part6, List.all_cons, List.all_nil, case4SourceBlock101RowsPart6Item0, case4SourceBlock101RowsPart6Item1, Bool.true_and]

theorem case4SourceBlock101KeysPart6 :
    case4RowsForBlock101Part6.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((101,⟨3,1,1,2,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock101KeysPart6Item0 (case4BoolAndTrue case4SourceBlock101KeysPart6Item1 rfl))

theorem case4SourceBlock101Rows :
    case4RangeCheck case4ActualBlockRowsOK 101 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock101.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock101RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock101RowsPart0 p hp

theorem case4SourceBlock101Keys :
    case4RangeCheck case4ActualBlockKeysOK 101 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock101.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock101KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock101KeysPart0 p hp


theorem case4SourceBlock102Enum :
    case4RangeCheck case4RowBlockCheck 102 1 = true :=
  case4BoundedRows_check 102 (by decide +kernel)

private theorem case4SourceBlock102RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry153.2)) && ((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry160.2)))) = true := by decide +kernel

theorem case4SourceBlock102RowsPart0Item0 : case4RowOk ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock102KeysPart0Item0 : decide (((102,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock102RowsPart0Item1 : case4RowOk ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock102KeysPart0Item1 : decide (((102,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock102RowsPart0Item2 : case4RowOk ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock102KeysPart0Item2 : decide (((102,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock102RowsPart0Item3 : case4RowOk ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock102KeysPart0Item3 : decide (((102,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock102RowsPart0 : case4RowsForBlock102Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock102Part0, List.all_cons, List.all_nil, case4SourceBlock102RowsPart0Item0, case4SourceBlock102RowsPart0Item1, case4SourceBlock102RowsPart0Item2, case4SourceBlock102RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock102KeysPart0 :
    case4RowsForBlock102Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock102KeysPart0Item0 (case4BoolAndTrue case4SourceBlock102KeysPart0Item1 (case4BoolAndTrue case4SourceBlock102KeysPart0Item2 (case4BoolAndTrue case4SourceBlock102KeysPart0Item3 rfl))))

theorem case4SourceBlock102RowsPart1Item0 : case4RowOk ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock102KeysPart1Item0 : decide (((102,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock102RowsPart1Item1 : case4RowOk ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock102KeysPart1Item1 : decide (((102,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry153 case4BEntryMem153 (by decide))

theorem case4SourceBlock102RowsPart1Item2 : case4RowOk ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock102KeysPart1Item2 : decide (((102,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock102RowsPart1Item3 : case4RowOk ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock102KeysPart1Item3 : decide (((102,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock102RowsPart1 : case4RowsForBlock102Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock102Part1, List.all_cons, List.all_nil, case4SourceBlock102RowsPart1Item0, case4SourceBlock102RowsPart1Item1, case4SourceBlock102RowsPart1Item2, case4SourceBlock102RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock102KeysPart1 :
    case4RowsForBlock102Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock102KeysPart1Item0 (case4BoolAndTrue case4SourceBlock102KeysPart1Item1 (case4BoolAndTrue case4SourceBlock102KeysPart1Item2 (case4BoolAndTrue case4SourceBlock102KeysPart1Item3 rfl))))

private theorem case4SourceBlock102RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry161.2) && ((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry162.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry168.2))) && (((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry169.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry184.2)) && ((sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 102) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock102RowsPart2Item0 : case4RowOk ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).1).1)
theorem case4SourceBlock102KeysPart2Item0 : decide (((102,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock102RowsPart2Item1 : case4RowOk ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock102KeysPart2Item1 : decide (((102,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry162 case4BEntryMem162 (by decide))

theorem case4SourceBlock102RowsPart2Item2 : case4RowOk ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock102KeysPart2Item2 : decide (((102,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock102RowsPart2Item3 : case4RowOk ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock102KeysPart2Item3 : decide (((102,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry169 case4BEntryMem169 (by decide))

theorem case4SourceBlock102RowsPart2 : case4RowsForBlock102Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock102Part2, List.all_cons, List.all_nil, case4SourceBlock102RowsPart2Item0, case4SourceBlock102RowsPart2Item1, case4SourceBlock102RowsPart2Item2, case4SourceBlock102RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock102KeysPart2 :
    case4RowsForBlock102Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,0,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock102KeysPart2Item0 (case4BoolAndTrue case4SourceBlock102KeysPart2Item1 (case4BoolAndTrue case4SourceBlock102KeysPart2Item2 (case4BoolAndTrue case4SourceBlock102KeysPart2Item3 rfl))))

theorem case4SourceBlock102RowsPart3Item0 : case4RowOk ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock102KeysPart3Item0 : decide (((102,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry184 case4BEntryMem184 (by decide))

theorem case4SourceBlock102RowsPart3Item1 : case4RowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock102KeysPart3Item1 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock102RowsPart3Item2 : case4RowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock102RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock102KeysPart3Item2 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock102RowsPart3 : case4RowsForBlock102Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock102Part3, List.all_cons, List.all_nil, case4SourceBlock102RowsPart3Item0, case4SourceBlock102RowsPart3Item1, case4SourceBlock102RowsPart3Item2, Bool.true_and]

theorem case4SourceBlock102KeysPart3 :
    case4RowsForBlock102Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,0,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock102KeysPart3Item0 (case4BoolAndTrue case4SourceBlock102KeysPart3Item1 (case4BoolAndTrue case4SourceBlock102KeysPart3Item2 rfl)))

theorem case4SourceBlock102Rows :
    case4RangeCheck case4ActualBlockRowsOK 102 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock102.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock102RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock102RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock102RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock102RowsPart0 p hp

theorem case4SourceBlock102Keys :
    case4RangeCheck case4ActualBlockKeysOK 102 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock102.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock102KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock102KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock102KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock102KeysPart0 p hp


theorem case4SourceBlock103Enum :
    case4RangeCheck case4RowBlockCheck 103 1 = true :=
  case4BoundedRows_check 103 (by decide +kernel)

private theorem case4SourceBlock103RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry160.2)) && ((sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock103RowsPart0Item0 : case4RowOk ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock103KeysPart0Item0 : decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock103RowsPart0Item1 : case4RowOk ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock103KeysPart0Item1 : decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock103RowsPart0Item2 : case4RowOk ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock103KeysPart0Item2 : decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock103RowsPart0Item3 : case4RowOk ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock103KeysPart0Item3 : decide (((103,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock103RowsPart0 : case4RowsForBlock103Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock103Part0, List.all_cons, List.all_nil, case4SourceBlock103RowsPart0Item0, case4SourceBlock103RowsPart0Item1, case4SourceBlock103RowsPart0Item2, case4SourceBlock103RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock103KeysPart0 :
    case4RowsForBlock103Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock103KeysPart0Item0 (case4BoolAndTrue case4SourceBlock103KeysPart0Item1 (case4BoolAndTrue case4SourceBlock103KeysPart0Item2 (case4BoolAndTrue case4SourceBlock103KeysPart0Item3 rfl))))

theorem case4SourceBlock103RowsPart1Item0 : case4RowOk ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock103KeysPart1Item0 : decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock103RowsPart1Item1 : case4RowOk ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock103KeysPart1Item1 : decide (((103,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock103RowsPart1Item2 : case4RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock103KeysPart1Item2 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock103RowsPart1Item3 : case4RowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock103RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock103KeysPart1Item3 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock103RowsPart1 : case4RowsForBlock103Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock103Part1, List.all_cons, List.all_nil, case4SourceBlock103RowsPart1Item0, case4SourceBlock103RowsPart1Item1, case4SourceBlock103RowsPart1Item2, case4SourceBlock103RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock103KeysPart1 :
    case4RowsForBlock103Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock103KeysPart1Item0 (case4BoolAndTrue case4SourceBlock103KeysPart1Item1 (case4BoolAndTrue case4SourceBlock103KeysPart1Item2 (case4BoolAndTrue case4SourceBlock103KeysPart1Item3 rfl))))

private theorem case4SourceBlock103RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 103) case4BEntry217.2)) = true := by decide +kernel

theorem case4SourceBlock103RowsPart2Item0 : case4RowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock103RowsPart2Item0_batch).1)
theorem case4SourceBlock103KeysPart2Item0 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock103RowsPart2Item1 : case4RowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock103RowsPart2Item0_batch).2)
theorem case4SourceBlock103KeysPart2Item1 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock103RowsPart2 : case4RowsForBlock103Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock103Part2, List.all_cons, List.all_nil, case4SourceBlock103RowsPart2Item0, case4SourceBlock103RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock103KeysPart2 :
    case4RowsForBlock103Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock103KeysPart2Item0 (case4BoolAndTrue case4SourceBlock103KeysPart2Item1 rfl))

theorem case4SourceBlock103Rows :
    case4RangeCheck case4ActualBlockRowsOK 103 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock103.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock103RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock103RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock103RowsPart0 p hp

theorem case4SourceBlock103Keys :
    case4RangeCheck case4ActualBlockKeysOK 103 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock103.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock103KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock103KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock103KeysPart0 p hp


theorem case4SourceBlock104Enum :
    case4RangeCheck case4RowBlockCheck 104 1 = true :=
  case4BoundedRows_check 104 (by decide +kernel)

private theorem case4SourceBlock104RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry211.2))) && (((sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry213.2)) && ((sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 104) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock104RowsPart0Item0 : case4RowOk ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock104KeysPart0Item0 : decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock104RowsPart0Item1 : case4RowOk ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock104KeysPart0Item1 : decide (((104,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock104RowsPart0Item2 : case4RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock104KeysPart0Item2 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock104RowsPart0Item3 : case4RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock104KeysPart0Item3 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock104RowsPart0 : case4RowsForBlock104Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock104Part0, List.all_cons, List.all_nil, case4SourceBlock104RowsPart0Item0, case4SourceBlock104RowsPart0Item1, case4SourceBlock104RowsPart0Item2, case4SourceBlock104RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock104KeysPart0 :
    case4RowsForBlock104Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock104KeysPart0Item0 (case4BoolAndTrue case4SourceBlock104KeysPart0Item1 (case4BoolAndTrue case4SourceBlock104KeysPart0Item2 (case4BoolAndTrue case4SourceBlock104KeysPart0Item3 rfl))))

theorem case4SourceBlock104RowsPart1Item0 : case4RowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock104KeysPart1Item0 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock104RowsPart1Item1 : case4RowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock104KeysPart1Item1 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock104RowsPart1Item2 : case4RowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock104KeysPart1Item2 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock104RowsPart1Item3 : case4RowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock104RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock104KeysPart1Item3 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock104RowsPart1 : case4RowsForBlock104Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock104Part1, List.all_cons, List.all_nil, case4SourceBlock104RowsPart1Item0, case4SourceBlock104RowsPart1Item1, case4SourceBlock104RowsPart1Item2, case4SourceBlock104RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock104KeysPart1 :
    case4RowsForBlock104Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock104KeysPart1Item0 (case4BoolAndTrue case4SourceBlock104KeysPart1Item1 (case4BoolAndTrue case4SourceBlock104KeysPart1Item2 (case4BoolAndTrue case4SourceBlock104KeysPart1Item3 rfl))))

theorem case4SourceBlock104Rows :
    case4RangeCheck case4ActualBlockRowsOK 104 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock104.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock104RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock104RowsPart0 p hp

theorem case4SourceBlock104Keys :
    case4RangeCheck case4ActualBlockKeysOK 104 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock104.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock104KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock104KeysPart0 p hp


theorem case4SourceBlock105Enum :
    case4RangeCheck case4RowBlockCheck 105 1 = true :=
  case4BoundedRows_check 105 (by decide +kernel)

private theorem case4SourceBlock105RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry219.2)))) = true := by decide +kernel

theorem case4SourceBlock105RowsPart0Item0 : case4RowOk ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock105KeysPart0Item0 : decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock105RowsPart0Item1 : case4RowOk ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock105KeysPart0Item1 : decide (((105,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock105RowsPart0Item2 : case4RowOk ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock105KeysPart0Item2 : decide (((105,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock105RowsPart0Item3 : case4RowOk ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock105KeysPart0Item3 : decide (((105,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock105RowsPart0 : case4RowsForBlock105Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock105Part0, List.all_cons, List.all_nil, case4SourceBlock105RowsPart0Item0, case4SourceBlock105RowsPart0Item1, case4SourceBlock105RowsPart0Item2, case4SourceBlock105RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock105KeysPart0 :
    case4RowsForBlock105Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock105KeysPart0Item0 (case4BoolAndTrue case4SourceBlock105KeysPart0Item1 (case4BoolAndTrue case4SourceBlock105KeysPart0Item2 (case4BoolAndTrue case4SourceBlock105KeysPart0Item3 rfl))))

theorem case4SourceBlock105RowsPart1Item0 : case4RowOk ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock105KeysPart1Item0 : decide (((105,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock105RowsPart1Item1 : case4RowOk ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock105KeysPart1Item1 : decide (((105,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock105RowsPart1Item2 : case4RowOk ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock105KeysPart1Item2 : decide (((105,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock105RowsPart1Item3 : case4RowOk ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock105RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock105KeysPart1Item3 : decide (((105,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock105RowsPart1 : case4RowsForBlock105Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock105Part1, List.all_cons, List.all_nil, case4SourceBlock105RowsPart1Item0, case4SourceBlock105RowsPart1Item1, case4SourceBlock105RowsPart1Item2, case4SourceBlock105RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock105KeysPart1 :
    case4RowsForBlock105Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock105KeysPart1Item0 (case4BoolAndTrue case4SourceBlock105KeysPart1Item1 (case4BoolAndTrue case4SourceBlock105KeysPart1Item2 (case4BoolAndTrue case4SourceBlock105KeysPart1Item3 rfl))))

private theorem case4SourceBlock105RowsPart2Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 105) case4BEntry222.2) = true := by decide +kernel

theorem case4SourceBlock105RowsPart2Item0 : case4RowOk ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero case4SourceBlock105RowsPart2Item0_batch)
theorem case4SourceBlock105KeysPart2Item0 : decide (((105,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((105,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock105RowsPart2 : case4RowsForBlock105Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock105Part2, List.all_cons, List.all_nil, case4SourceBlock105RowsPart2Item0, Bool.true_and]

theorem case4SourceBlock105KeysPart2 :
    case4RowsForBlock105Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock105KeysPart2Item0 rfl)

theorem case4SourceBlock105Rows :
    case4RangeCheck case4ActualBlockRowsOK 105 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock105.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock105RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock105RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock105RowsPart0 p hp

theorem case4SourceBlock105Keys :
    case4RangeCheck case4ActualBlockKeysOK 105 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock105.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock105KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock105KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock105KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
