module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock106Enum :
    case4RangeCheck case4RowBlockCheck 106 1 = true :=
  case4BoundedRows_check 106 (by decide +kernel)

private theorem case4SourceBlock106RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock106RowsPart0Item0 : case4RowOk ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock106KeysPart0Item0 : decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock106RowsPart0Item1 : case4RowOk ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock106KeysPart0Item1 : decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock106RowsPart0Item2 : case4RowOk ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock106KeysPart0Item2 : decide (((106,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock106RowsPart0Item3 : case4RowOk ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock106KeysPart0Item3 : decide (((106,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock106RowsPart0 : case4RowsForBlock106Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock106Part0, List.all_cons, List.all_nil, case4SourceBlock106RowsPart0Item0, case4SourceBlock106RowsPart0Item1, case4SourceBlock106RowsPart0Item2, case4SourceBlock106RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock106KeysPart0 :
    case4RowsForBlock106Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock106KeysPart0Item0 (case4BoolAndTrue case4SourceBlock106KeysPart0Item1 (case4BoolAndTrue case4SourceBlock106KeysPart0Item2 (case4BoolAndTrue case4SourceBlock106KeysPart0Item3 rfl))))

theorem case4SourceBlock106RowsPart1Item0 : case4RowOk ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock106KeysPart1Item0 : decide (((106,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock106RowsPart1Item1 : case4RowOk ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock106KeysPart1Item1 : decide (((106,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock106RowsPart1Item2 : case4RowOk ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock106KeysPart1Item2 : decide (((106,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock106RowsPart1Item3 : case4RowOk ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock106KeysPart1Item3 : decide (((106,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock106RowsPart1 : case4RowsForBlock106Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock106Part1, List.all_cons, List.all_nil, case4SourceBlock106RowsPart1Item0, case4SourceBlock106RowsPart1Item1, case4SourceBlock106RowsPart1Item2, case4SourceBlock106RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock106KeysPart1 :
    case4RowsForBlock106Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock106KeysPart1Item0 (case4BoolAndTrue case4SourceBlock106KeysPart1Item1 (case4BoolAndTrue case4SourceBlock106KeysPart1Item2 (case4BoolAndTrue case4SourceBlock106KeysPart1Item3 rfl))))

private theorem case4SourceBlock106RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry219.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry220.2)) && ((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry222.2) && ((sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry223.2) && (sparseRow (case4LookupBlock case4BlockCache 106) case4BEntry239.2)))) = true := by decide +kernel

theorem case4SourceBlock106RowsPart2Item0 : case4RowOk ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart2Item0_batch).1).1)
theorem case4SourceBlock106KeysPart2Item0 : decide (((106,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock106RowsPart2Item1 : case4RowOk ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart2Item0_batch).1).2)
theorem case4SourceBlock106KeysPart2Item1 : decide (((106,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock106RowsPart2Item2 : case4RowOk ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart2Item0_batch).2).1)
theorem case4SourceBlock106KeysPart2Item2 : decide (((106,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock106RowsPart2Item3 : case4RowOk ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock106KeysPart2Item3 : decide (((106,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock106RowsPart2 : case4RowsForBlock106Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock106Part2, List.all_cons, List.all_nil, case4SourceBlock106RowsPart2Item0, case4SourceBlock106RowsPart2Item1, case4SourceBlock106RowsPart2Item2, case4SourceBlock106RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock106KeysPart2 :
    case4RowsForBlock106Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock106KeysPart2Item0 (case4BoolAndTrue case4SourceBlock106KeysPart2Item1 (case4BoolAndTrue case4SourceBlock106KeysPart2Item2 (case4BoolAndTrue case4SourceBlock106KeysPart2Item3 rfl))))

theorem case4SourceBlock106RowsPart3Item0 : case4RowOk ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock106RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock106KeysPart3Item0 : decide (((106,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((106,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock106RowsPart3 : case4RowsForBlock106Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock106Part3, List.all_cons, List.all_nil, case4SourceBlock106RowsPart3Item0, Bool.true_and]

theorem case4SourceBlock106KeysPart3 :
    case4RowsForBlock106Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock106KeysPart3Item0 rfl)

theorem case4SourceBlock106Rows :
    case4RangeCheck case4ActualBlockRowsOK 106 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock106.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock106RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock106RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock106RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock106RowsPart0 p hp

theorem case4SourceBlock106Keys :
    case4RangeCheck case4ActualBlockKeysOK 106 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock106.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock106KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock106KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock106KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock106KeysPart0 p hp


theorem case4SourceBlock107Enum :
    case4RangeCheck case4RowBlockCheck 107 1 = true :=
  case4BoundedRows_check 107 (by decide +kernel)

private theorem case4SourceBlock107RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry216.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock107RowsPart0Item0 : case4RowOk ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock107KeysPart0Item0 : decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock107RowsPart0Item1 : case4RowOk ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock107KeysPart0Item1 : decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock107RowsPart0Item2 : case4RowOk ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock107KeysPart0Item2 : decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock107RowsPart0Item3 : case4RowOk ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock107KeysPart0Item3 : decide (((107,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock107RowsPart0 : case4RowsForBlock107Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock107Part0, List.all_cons, List.all_nil, case4SourceBlock107RowsPart0Item0, case4SourceBlock107RowsPart0Item1, case4SourceBlock107RowsPart0Item2, case4SourceBlock107RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock107KeysPart0 :
    case4RowsForBlock107Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock107KeysPart0Item0 (case4BoolAndTrue case4SourceBlock107KeysPart0Item1 (case4BoolAndTrue case4SourceBlock107KeysPart0Item2 (case4BoolAndTrue case4SourceBlock107KeysPart0Item3 rfl))))

theorem case4SourceBlock107RowsPart1Item0 : case4RowOk ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock107KeysPart1Item0 : decide (((107,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock107RowsPart1Item1 : case4RowOk ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock107KeysPart1Item1 : decide (((107,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock107RowsPart1Item2 : case4RowOk ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock107KeysPart1Item2 : decide (((107,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey) case4BEntry216 case4BEntryMem216 (by decide))

theorem case4SourceBlock107RowsPart1Item3 : case4RowOk ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock107KeysPart1Item3 : decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock107RowsPart1 : case4RowsForBlock107Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock107Part1, List.all_cons, List.all_nil, case4SourceBlock107RowsPart1Item0, case4SourceBlock107RowsPart1Item1, case4SourceBlock107RowsPart1Item2, case4SourceBlock107RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock107KeysPart1 :
    case4RowsForBlock107Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,6,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock107KeysPart1Item0 (case4BoolAndTrue case4SourceBlock107KeysPart1Item1 (case4BoolAndTrue case4SourceBlock107KeysPart1Item2 (case4BoolAndTrue case4SourceBlock107KeysPart1Item3 rfl))))

private theorem case4SourceBlock107RowsPart2Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry219.2)) && ((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry221.2))) && (((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry223.2)) && ((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry224.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry225.2)))) = true := by decide +kernel

theorem case4SourceBlock107RowsPart2Item0 : case4RowOk ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).1).1).1)
theorem case4SourceBlock107KeysPart2Item0 : decide (((107,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock107RowsPart2Item1 : case4RowOk ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).1).1).2)
theorem case4SourceBlock107KeysPart2Item1 : decide (((107,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock107RowsPart2Item2 : case4RowOk ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock107KeysPart2Item2 : decide (((107,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock107RowsPart2Item3 : case4RowOk ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock107KeysPart2Item3 : decide (((107,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey) case4BEntry221 case4BEntryMem221 (by decide))

theorem case4SourceBlock107RowsPart2 : case4RowsForBlock107Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock107Part2, List.all_cons, List.all_nil, case4SourceBlock107RowsPart2Item0, case4SourceBlock107RowsPart2Item1, case4SourceBlock107RowsPart2Item2, case4SourceBlock107RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock107KeysPart2 :
    case4RowsForBlock107Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,4,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock107KeysPart2Item0 (case4BoolAndTrue case4SourceBlock107KeysPart2Item1 (case4BoolAndTrue case4SourceBlock107KeysPart2Item2 (case4BoolAndTrue case4SourceBlock107KeysPart2Item3 rfl))))

theorem case4SourceBlock107RowsPart3Item0 : case4RowOk ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).2).1).1)
theorem case4SourceBlock107KeysPart3Item0 : decide (((107,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock107RowsPart3Item1 : case4RowOk ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).2).1).2)
theorem case4SourceBlock107KeysPart3Item1 : decide (((107,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock107RowsPart3Item2 : case4RowOk ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock107KeysPart3Item2 : decide (((107,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey) case4BEntry224 case4BEntryMem224 (by decide))

theorem case4SourceBlock107RowsPart3Item3 : case4RowOk ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock107KeysPart3Item3 : decide (((107,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey) case4BEntry225 case4BEntryMem225 (by decide))

theorem case4SourceBlock107RowsPart3 : case4RowsForBlock107Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock107Part3, List.all_cons, List.all_nil, case4SourceBlock107RowsPart3Item0, case4SourceBlock107RowsPart3Item1, case4SourceBlock107RowsPart3Item2, case4SourceBlock107RowsPart3Item3, Bool.true_and]

theorem case4SourceBlock107KeysPart3 :
    case4RowsForBlock107Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,0,3⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock107KeysPart3Item0 (case4BoolAndTrue case4SourceBlock107KeysPart3Item1 (case4BoolAndTrue case4SourceBlock107KeysPart3Item2 (case4BoolAndTrue case4SourceBlock107KeysPart3Item3 rfl))))

private theorem case4SourceBlock107RowsPart4Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry240.2)) && ((sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry248.2) && (sparseRow (case4LookupBlock case4BlockCache 107) case4BEntry250.2))) = true := by decide +kernel

theorem case4SourceBlock107RowsPart4Item0 : case4RowOk ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart4Item0_batch).1).1)
theorem case4SourceBlock107KeysPart4Item0 : decide (((107,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock107RowsPart4Item1 : case4RowOk ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart4Item0_batch).1).2)
theorem case4SourceBlock107KeysPart4Item1 : decide (((107,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock107RowsPart4Item2 : case4RowOk ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart4Item0_batch).2).1)
theorem case4SourceBlock107KeysPart4Item2 : decide (((107,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey) case4BEntry248 case4BEntryMem248 (by decide))

theorem case4SourceBlock107RowsPart4Item3 : case4RowOk ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock107RowsPart4Item0_batch).2).2)
theorem case4SourceBlock107KeysPart4Item3 : decide (((107,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((107,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey) case4BEntry250 case4BEntryMem250 (by decide))

theorem case4SourceBlock107RowsPart4 : case4RowsForBlock107Part4.all case4RowOk = true := by
  simp only [case4RowsForBlock107Part4, List.all_cons, List.all_nil, case4SourceBlock107RowsPart4Item0, case4SourceBlock107RowsPart4Item1, case4SourceBlock107RowsPart4Item2, case4SourceBlock107RowsPart4Item3, Bool.true_and]

theorem case4SourceBlock107KeysPart4 :
    case4RowsForBlock107Part4.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((107,⟨3,1,1,2,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock107KeysPart4Item0 (case4BoolAndTrue case4SourceBlock107KeysPart4Item1 (case4BoolAndTrue case4SourceBlock107KeysPart4Item2 (case4BoolAndTrue case4SourceBlock107KeysPart4Item3 rfl))))

theorem case4SourceBlock107Rows :
    case4RangeCheck case4ActualBlockRowsOK 107 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock107.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock107RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock107RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock107RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock107RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock107RowsPart0 p hp

theorem case4SourceBlock107Keys :
    case4RangeCheck case4ActualBlockKeysOK 107 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock107.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case4SourceBlock107KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock107KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock107KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock107KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock107KeysPart0 p hp


theorem case4SourceBlock108Enum :
    case4RangeCheck case4RowBlockCheck 108 1 = true :=
  case4BoundedRows_check 108 (by decide +kernel)

private theorem case4SourceBlock108RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry151.2))) && (((sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry152.2) && (sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry159.2)) && ((sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry160.2) && (sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry161.2)))) = true := by decide +kernel

theorem case4SourceBlock108RowsPart0Item0 : case4RowOk ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock108KeysPart0Item0 : decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock108RowsPart0Item1 : case4RowOk ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock108KeysPart0Item1 : decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock108RowsPart0Item2 : case4RowOk ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock108KeysPart0Item2 : decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock108RowsPart0Item3 : case4RowOk ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock108KeysPart0Item3 : decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock108RowsPart0 : case4RowsForBlock108Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock108Part0, List.all_cons, List.all_nil, case4SourceBlock108RowsPart0Item0, case4SourceBlock108RowsPart0Item1, case4SourceBlock108RowsPart0Item2, case4SourceBlock108RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock108KeysPart0 :
    case4RowsForBlock108Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock108KeysPart0Item0 (case4BoolAndTrue case4SourceBlock108KeysPart0Item1 (case4BoolAndTrue case4SourceBlock108KeysPart0Item2 (case4BoolAndTrue case4SourceBlock108KeysPart0Item3 rfl))))

theorem case4SourceBlock108RowsPart1Item0 : case4RowOk ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock108KeysPart1Item0 : decide (((108,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry152 case4BEntryMem152 (by decide))

theorem case4SourceBlock108RowsPart1Item1 : case4RowOk ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock108KeysPart1Item1 : decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock108RowsPart1Item2 : case4RowOk ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock108KeysPart1Item2 : decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock108RowsPart1Item3 : case4RowOk ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock108RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock108KeysPart1Item3 : decide (((108,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry161 case4BEntryMem161 (by decide))

theorem case4SourceBlock108RowsPart1 : case4RowsForBlock108Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock108Part1, List.all_cons, List.all_nil, case4SourceBlock108RowsPart1Item0, case4SourceBlock108RowsPart1Item1, case4SourceBlock108RowsPart1Item2, case4SourceBlock108RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock108KeysPart1 :
    case4RowsForBlock108Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,0,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock108KeysPart1Item0 (case4BoolAndTrue case4SourceBlock108KeysPart1Item1 (case4BoolAndTrue case4SourceBlock108KeysPart1Item2 (case4BoolAndTrue case4SourceBlock108KeysPart1Item3 rfl))))

private theorem case4SourceBlock108RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry168.2) && (sparseRow (case4LookupBlock case4BlockCache 108) case4BEntry210.2)) = true := by decide +kernel

theorem case4SourceBlock108RowsPart2Item0 : case4RowOk ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock108RowsPart2Item0_batch).1)
theorem case4SourceBlock108KeysPart2Item0 : decide (((108,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry168 case4BEntryMem168 (by decide))

theorem case4SourceBlock108RowsPart2Item1 : case4RowOk ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock108RowsPart2Item0_batch).2)
theorem case4SourceBlock108KeysPart2Item1 : decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock108RowsPart2 : case4RowsForBlock108Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock108Part2, List.all_cons, List.all_nil, case4SourceBlock108RowsPart2Item0, case4SourceBlock108RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock108KeysPart2 :
    case4RowsForBlock108Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock108KeysPart2Item0 (case4BoolAndTrue case4SourceBlock108KeysPart2Item1 rfl))

theorem case4SourceBlock108Rows :
    case4RangeCheck case4ActualBlockRowsOK 108 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock108.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock108RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock108RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock108RowsPart0 p hp

theorem case4SourceBlock108Keys :
    case4RangeCheck case4ActualBlockKeysOK 108 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock108.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock108KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock108KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock108KeysPart0 p hp


theorem case4SourceBlock109Enum :
    case4RangeCheck case4RowBlockCheck 109 1 = true :=
  case4BoundedRows_check 109 (by decide +kernel)

private theorem case4SourceBlock109RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry148.2) && ((sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry149.2) && (sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry150.2))) && ((sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry159.2) && ((sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 109) case4BEntry211.2)))) = true := by decide +kernel

theorem case4SourceBlock109RowsPart0Item0 : case4RowOk ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).1).1)
theorem case4SourceBlock109KeysPart0Item0 : decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock109RowsPart0Item1 : case4RowOk ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock109KeysPart0Item1 : decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock109RowsPart0Item2 : case4RowOk ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock109KeysPart0Item2 : decide (((109,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock109RowsPart0Item3 : case4RowOk ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).2).1)
theorem case4SourceBlock109KeysPart0Item3 : decide (((109,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock109RowsPart0 : case4RowsForBlock109Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock109Part0, List.all_cons, List.all_nil, case4SourceBlock109RowsPart0Item0, case4SourceBlock109RowsPart0Item1, case4SourceBlock109RowsPart0Item2, case4SourceBlock109RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock109KeysPart0 :
    case4RowsForBlock109Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((109,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock109KeysPart0Item0 (case4BoolAndTrue case4SourceBlock109KeysPart0Item1 (case4BoolAndTrue case4SourceBlock109KeysPart0Item2 (case4BoolAndTrue case4SourceBlock109KeysPart0Item3 rfl))))

theorem case4SourceBlock109RowsPart1Item0 : case4RowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock109KeysPart1Item0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock109RowsPart1Item1 : case4RowOk ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock109RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock109KeysPart1Item1 : decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock109RowsPart1 : case4RowsForBlock109Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock109Part1, List.all_cons, List.all_nil, case4SourceBlock109RowsPart1Item0, case4SourceBlock109RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock109KeysPart1 :
    case4RowsForBlock109Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock109KeysPart1Item0 (case4BoolAndTrue case4SourceBlock109KeysPart1Item1 rfl))

theorem case4SourceBlock109Rows :
    case4RangeCheck case4ActualBlockRowsOK 109 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock109.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock109RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock109RowsPart0 p hp

theorem case4SourceBlock109Keys :
    case4RangeCheck case4ActualBlockKeysOK 109 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock109.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock109KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock109KeysPart0 p hp


theorem case4SourceBlock110Enum :
    case4RangeCheck case4RowBlockCheck 110 1 = true :=
  case4BoundedRows_check 110 (by decide +kernel)

private theorem case4SourceBlock110RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 110) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 110) case4BEntry210.2)) && ((sparseRow (case4LookupBlock case4BlockCache 110) case4BEntry211.2) && ((sparseRow (case4LookupBlock case4BlockCache 110) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 110) case4BEntry217.2)))) = true := by decide +kernel

theorem case4SourceBlock110RowsPart0Item0 : case4RowOk ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock110RowsPart0Item0_batch).1).1)
theorem case4SourceBlock110KeysPart0Item0 : decide (((110,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((110,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock110RowsPart0Item1 : case4RowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock110RowsPart0Item0_batch).1).2)
theorem case4SourceBlock110KeysPart0Item1 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock110RowsPart0Item2 : case4RowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock110RowsPart0Item0_batch).2).1)
theorem case4SourceBlock110KeysPart0Item2 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock110RowsPart0Item3 : case4RowOk ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock110RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock110KeysPart0Item3 : decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock110RowsPart0 : case4RowsForBlock110Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock110Part0, List.all_cons, List.all_nil, case4SourceBlock110RowsPart0Item0, case4SourceBlock110RowsPart0Item1, case4SourceBlock110RowsPart0Item2, case4SourceBlock110RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock110KeysPart0 :
    case4RowsForBlock110Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock110KeysPart0Item0 (case4BoolAndTrue case4SourceBlock110KeysPart0Item1 (case4BoolAndTrue case4SourceBlock110KeysPart0Item2 (case4BoolAndTrue case4SourceBlock110KeysPart0Item3 rfl))))

theorem case4SourceBlock110RowsPart1Item0 : case4RowOk ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock110RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock110KeysPart1Item0 : decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock110RowsPart1 : case4RowsForBlock110Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock110Part1, List.all_cons, List.all_nil, case4SourceBlock110RowsPart1Item0, Bool.true_and]

theorem case4SourceBlock110KeysPart1 :
    case4RowsForBlock110Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock110KeysPart1Item0 rfl)

theorem case4SourceBlock110Rows :
    case4RangeCheck case4ActualBlockRowsOK 110 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock110.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock110RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock110RowsPart0 p hp

theorem case4SourceBlock110Keys :
    case4RangeCheck case4ActualBlockKeysOK 110 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock110.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock110KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock110KeysPart0 p hp


theorem case4SourceBlock111Enum :
    case4RangeCheck case4RowBlockCheck 111 1 = true :=
  case4BoundedRows_check 111 (by decide +kernel)

private theorem case4SourceBlock111RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry210.2) && ((sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry212.2))) && ((sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry213.2) && ((sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 111) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock111RowsPart0Item0 : case4RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).1).1)
theorem case4SourceBlock111KeysPart0Item0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock111RowsPart0Item1 : case4RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock111KeysPart0Item1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock111RowsPart0Item2 : case4RowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock111KeysPart0Item2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock111RowsPart0Item3 : case4RowOk ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).2).1)
theorem case4SourceBlock111KeysPart0Item3 : decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock111RowsPart0 : case4RowsForBlock111Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock111Part0, List.all_cons, List.all_nil, case4SourceBlock111RowsPart0Item0, case4SourceBlock111RowsPart0Item1, case4SourceBlock111RowsPart0Item2, case4SourceBlock111RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock111KeysPart0 :
    case4RowsForBlock111Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock111KeysPart0Item0 (case4BoolAndTrue case4SourceBlock111KeysPart0Item1 (case4BoolAndTrue case4SourceBlock111KeysPart0Item2 (case4BoolAndTrue case4SourceBlock111KeysPart0Item3 rfl))))

theorem case4SourceBlock111RowsPart1Item0 : case4RowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock111KeysPart1Item0 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock111RowsPart1Item1 : case4RowOk ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock111RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock111KeysPart1Item1 : decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock111RowsPart1 : case4RowsForBlock111Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock111Part1, List.all_cons, List.all_nil, case4SourceBlock111RowsPart1Item0, case4SourceBlock111RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock111KeysPart1 :
    case4RowsForBlock111Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock111KeysPart1Item0 (case4BoolAndTrue case4SourceBlock111KeysPart1Item1 rfl))

theorem case4SourceBlock111Rows :
    case4RangeCheck case4ActualBlockRowsOK 111 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock111.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock111RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock111RowsPart0 p hp

theorem case4SourceBlock111Keys :
    case4RangeCheck case4ActualBlockKeysOK 111 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock111.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock111KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock111KeysPart0 p hp


theorem case4SourceBlock112Enum :
    case4RangeCheck case4RowBlockCheck 112 1 = true :=
  case4BoundedRows_check 112 (by decide +kernel)

private theorem case4SourceBlock112RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry219.2)))) = true := by decide +kernel

theorem case4SourceBlock112RowsPart0Item0 : case4RowOk ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock112KeysPart0Item0 : decide (((112,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock112RowsPart0Item1 : case4RowOk ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock112KeysPart0Item1 : decide (((112,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock112RowsPart0Item2 : case4RowOk ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock112KeysPart0Item2 : decide (((112,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock112RowsPart0Item3 : case4RowOk ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock112KeysPart0Item3 : decide (((112,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock112RowsPart0 : case4RowsForBlock112Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock112Part0, List.all_cons, List.all_nil, case4SourceBlock112RowsPart0Item0, case4SourceBlock112RowsPart0Item1, case4SourceBlock112RowsPart0Item2, case4SourceBlock112RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock112KeysPart0 :
    case4RowsForBlock112Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock112KeysPart0Item0 (case4BoolAndTrue case4SourceBlock112KeysPart0Item1 (case4BoolAndTrue case4SourceBlock112KeysPart0Item2 (case4BoolAndTrue case4SourceBlock112KeysPart0Item3 rfl))))

theorem case4SourceBlock112RowsPart1Item0 : case4RowOk ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock112KeysPart1Item0 : decide (((112,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock112RowsPart1Item1 : case4RowOk ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock112KeysPart1Item1 : decide (((112,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock112RowsPart1Item2 : case4RowOk ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock112KeysPart1Item2 : decide (((112,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock112RowsPart1Item3 : case4RowOk ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock112RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock112KeysPart1Item3 : decide (((112,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock112RowsPart1 : case4RowsForBlock112Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock112Part1, List.all_cons, List.all_nil, case4SourceBlock112RowsPart1Item0, case4SourceBlock112RowsPart1Item1, case4SourceBlock112RowsPart1Item2, case4SourceBlock112RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock112KeysPart1 :
    case4RowsForBlock112Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((112,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock112KeysPart1Item0 (case4BoolAndTrue case4SourceBlock112KeysPart1Item1 (case4BoolAndTrue case4SourceBlock112KeysPart1Item2 (case4BoolAndTrue case4SourceBlock112KeysPart1Item3 rfl))))

private theorem case4SourceBlock112RowsPart2Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 112) case4BEntry222.2) = true := by decide +kernel

theorem case4SourceBlock112RowsPart2Item0 : case4RowOk ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero case4SourceBlock112RowsPart2Item0_batch)
theorem case4SourceBlock112KeysPart2Item0 : decide (((112,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((112,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock112RowsPart2 : case4RowsForBlock112Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock112Part2, List.all_cons, List.all_nil, case4SourceBlock112RowsPart2Item0, Bool.true_and]

theorem case4SourceBlock112KeysPart2 :
    case4RowsForBlock112Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock112KeysPart2Item0 rfl)

theorem case4SourceBlock112Rows :
    case4RangeCheck case4ActualBlockRowsOK 112 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock112.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock112RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock112RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock112RowsPart0 p hp

theorem case4SourceBlock112Keys :
    case4RangeCheck case4ActualBlockKeysOK 112 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock112.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock112KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock112KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock112KeysPart0 p hp


theorem case4SourceBlock113Enum :
    case4RangeCheck case4RowBlockCheck 113 1 = true :=
  case4BoundedRows_check 113 (by decide +kernel)

private theorem case4SourceBlock113RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry215.2)) && ((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock113RowsPart0Item0 : case4RowOk ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock113KeysPart0Item0 : decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock113RowsPart0Item1 : case4RowOk ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock113KeysPart0Item1 : decide (((113,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock113RowsPart0Item2 : case4RowOk ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock113KeysPart0Item2 : decide (((113,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock113RowsPart0Item3 : case4RowOk ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock113KeysPart0Item3 : decide (((113,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock113RowsPart0 : case4RowsForBlock113Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock113Part0, List.all_cons, List.all_nil, case4SourceBlock113RowsPart0Item0, case4SourceBlock113RowsPart0Item1, case4SourceBlock113RowsPart0Item2, case4SourceBlock113RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock113KeysPart0 :
    case4RowsForBlock113Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock113KeysPart0Item0 (case4BoolAndTrue case4SourceBlock113KeysPart0Item1 (case4BoolAndTrue case4SourceBlock113KeysPart0Item2 (case4BoolAndTrue case4SourceBlock113KeysPart0Item3 rfl))))

theorem case4SourceBlock113RowsPart1Item0 : case4RowOk ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock113KeysPart1Item0 : decide (((113,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock113RowsPart1Item1 : case4RowOk ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock113KeysPart1Item1 : decide (((113,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey) case4BEntry215 case4BEntryMem215 (by decide))

theorem case4SourceBlock113RowsPart1Item2 : case4RowOk ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock113KeysPart1Item2 : decide (((113,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock113RowsPart1Item3 : case4RowOk ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock113KeysPart1Item3 : decide (((113,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock113RowsPart1 : case4RowsForBlock113Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock113Part1, List.all_cons, List.all_nil, case4SourceBlock113RowsPart1Item0, case4SourceBlock113RowsPart1Item1, case4SourceBlock113RowsPart1Item2, case4SourceBlock113RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock113KeysPart1 :
    case4RowsForBlock113Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,5,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock113KeysPart1Item0 (case4BoolAndTrue case4SourceBlock113KeysPart1Item1 (case4BoolAndTrue case4SourceBlock113KeysPart1Item2 (case4BoolAndTrue case4SourceBlock113KeysPart1Item3 rfl))))

private theorem case4SourceBlock113RowsPart2Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry219.2) && ((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry220.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry222.2))) && ((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry223.2) && ((sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry239.2) && (sparseRow (case4LookupBlock case4BlockCache 113) case4BEntry240.2)))) = true := by decide +kernel

theorem case4SourceBlock113RowsPart2Item0 : case4RowOk ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).1).1)
theorem case4SourceBlock113KeysPart2Item0 : decide (((113,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock113RowsPart2Item1 : case4RowOk ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).1).2).1)
theorem case4SourceBlock113KeysPart2Item1 : decide (((113,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey) case4BEntry220 case4BEntryMem220 (by decide))

theorem case4SourceBlock113RowsPart2Item2 : case4RowOk ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).1).2).2)
theorem case4SourceBlock113KeysPart2Item2 : decide (((113,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock113RowsPart2Item3 : case4RowOk ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).2).1)
theorem case4SourceBlock113KeysPart2Item3 : decide (((113,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey) case4BEntry223 case4BEntryMem223 (by decide))

theorem case4SourceBlock113RowsPart2 : case4RowsForBlock113Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock113Part2, List.all_cons, List.all_nil, case4SourceBlock113RowsPart2Item0, case4SourceBlock113RowsPart2Item1, case4SourceBlock113RowsPart2Item2, case4SourceBlock113RowsPart2Item3, Bool.true_and]

theorem case4SourceBlock113KeysPart2 :
    case4RowsForBlock113Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,3,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,1,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock113KeysPart2Item0 (case4BoolAndTrue case4SourceBlock113KeysPart2Item1 (case4BoolAndTrue case4SourceBlock113KeysPart2Item2 (case4BoolAndTrue case4SourceBlock113KeysPart2Item3 rfl))))

theorem case4SourceBlock113RowsPart3Item0 : case4RowOk ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).2).2).1)
theorem case4SourceBlock113KeysPart3Item0 : decide (((113,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock113RowsPart3Item1 : case4RowOk ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock113RowsPart2Item0_batch).2).2).2)
theorem case4SourceBlock113KeysPart3Item1 : decide (((113,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((113,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey) case4BEntry240 case4BEntryMem240 (by decide))

theorem case4SourceBlock113RowsPart3 : case4RowsForBlock113Part3.all case4RowOk = true := by
  simp only [case4RowsForBlock113Part3, List.all_cons, List.all_nil, case4SourceBlock113RowsPart3Item0, case4SourceBlock113RowsPart3Item1, Bool.true_and]

theorem case4SourceBlock113KeysPart3 :
    case4RowsForBlock113Part3.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((113,⟨3,1,1,2,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock113KeysPart3Item0 (case4BoolAndTrue case4SourceBlock113KeysPart3Item1 rfl))

theorem case4SourceBlock113Rows :
    case4RangeCheck case4ActualBlockRowsOK 113 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock113.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock113RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock113RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock113RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock113RowsPart0 p hp

theorem case4SourceBlock113Keys :
    case4RangeCheck case4ActualBlockKeysOK 113 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock113.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case4SourceBlock113KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock113KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock113KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock113KeysPart0 p hp


theorem case4SourceBlock114Enum :
    case4RangeCheck case4RowBlockCheck 114 1 = true :=
  case4BoundedRows_check 114 (by decide +kernel)

private theorem case4SourceBlock114RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry148.2) && ((sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry149.2) && (sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry150.2))) && ((sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry151.2) && ((sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry159.2) && (sparseRow (case4LookupBlock case4BlockCache 114) case4BEntry160.2)))) = true := by decide +kernel

theorem case4SourceBlock114RowsPart0Item0 : case4RowOk ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).1).1)
theorem case4SourceBlock114KeysPart0Item0 : decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock114RowsPart0Item1 : case4RowOk ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock114KeysPart0Item1 : decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock114RowsPart0Item2 : case4RowOk ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock114KeysPart0Item2 : decide (((114,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock114RowsPart0Item3 : case4RowOk ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).2).1)
theorem case4SourceBlock114KeysPart0Item3 : decide (((114,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry151 case4BEntryMem151 (by decide))

theorem case4SourceBlock114RowsPart0 : case4RowsForBlock114Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock114Part0, List.all_cons, List.all_nil, case4SourceBlock114RowsPart0Item0, case4SourceBlock114RowsPart0Item1, case4SourceBlock114RowsPart0Item2, case4SourceBlock114RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock114KeysPart0 :
    case4RowsForBlock114Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock114KeysPart0Item0 (case4BoolAndTrue case4SourceBlock114KeysPart0Item1 (case4BoolAndTrue case4SourceBlock114KeysPart0Item2 (case4BoolAndTrue case4SourceBlock114KeysPart0Item3 rfl))))

theorem case4SourceBlock114RowsPart1Item0 : case4RowOk ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock114KeysPart1Item0 : decide (((114,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock114RowsPart1Item1 : case4RowOk ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock114RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock114KeysPart1Item1 : decide (((114,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((114,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry160 case4BEntryMem160 (by decide))

theorem case4SourceBlock114RowsPart1 : case4RowsForBlock114Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock114Part1, List.all_cons, List.all_nil, case4SourceBlock114RowsPart1Item0, case4SourceBlock114RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock114KeysPart1 :
    case4RowsForBlock114Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((114,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock114KeysPart1Item0 (case4BoolAndTrue case4SourceBlock114KeysPart1Item1 rfl))

theorem case4SourceBlock114Rows :
    case4RangeCheck case4ActualBlockRowsOK 114 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock114.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock114 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock114RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock114RowsPart0 p hp

theorem case4SourceBlock114Keys :
    case4RangeCheck case4ActualBlockKeysOK 114 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock114.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock114 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock114KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock114KeysPart0 p hp


theorem case4SourceBlock115Enum :
    case4RangeCheck case4RowBlockCheck 115 1 = true :=
  case4BoundedRows_check 115 (by decide +kernel)

private theorem case4SourceBlock115RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 115) case4BEntry148.2) && ((sparseRow (case4LookupBlock case4BlockCache 115) case4BEntry149.2) && (sparseRow (case4LookupBlock case4BlockCache 115) case4BEntry210.2))) = true := by decide +kernel

theorem case4SourceBlock115RowsPart0Item0 : case4RowOk ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock115RowsPart0Item0_batch).1)
theorem case4SourceBlock115KeysPart0Item0 : decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock115RowsPart0Item1 : case4RowOk ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock115RowsPart0Item0_batch).2).1)
theorem case4SourceBlock115KeysPart0Item1 : decide (((115,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((115,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock115RowsPart0Item2 : case4RowOk ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock115RowsPart0Item0_batch).2).2)
theorem case4SourceBlock115KeysPart0Item2 : decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock115RowsPart0 : case4RowsForBlock115Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock115Part0, List.all_cons, List.all_nil, case4SourceBlock115RowsPart0Item0, case4SourceBlock115RowsPart0Item1, case4SourceBlock115RowsPart0Item2, Bool.true_and]

theorem case4SourceBlock115KeysPart0 :
    case4RowsForBlock115Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((115,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true))) = true
  exact (case4BoolAndTrue case4SourceBlock115KeysPart0Item0 (case4BoolAndTrue case4SourceBlock115KeysPart0Item1 (case4BoolAndTrue case4SourceBlock115KeysPart0Item2 rfl)))

theorem case4SourceBlock115Rows :
    case4RangeCheck case4ActualBlockRowsOK 115 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock115.all case4RowOk) = true
  exact case4SourceBlock115RowsPart0

theorem case4SourceBlock115Keys :
    case4RangeCheck case4ActualBlockKeysOK 115 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock115.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock115KeysPart0


theorem case4SourceBlock116Enum :
    case4RangeCheck case4RowBlockCheck 116 1 = true :=
  case4BoundedRows_check 116 (by decide +kernel)

private theorem case4SourceBlock116RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 116) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 116) case4BEntry211.2)) = true := by decide +kernel

theorem case4SourceBlock116RowsPart0Item0 : case4RowOk ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock116RowsPart0Item0_batch).1)
theorem case4SourceBlock116KeysPart0Item0 : decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock116RowsPart0Item1 : case4RowOk ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock116RowsPart0Item0_batch).2)
theorem case4SourceBlock116KeysPart0Item1 : decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock116RowsPart0 : case4RowsForBlock116Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock116Part0, List.all_cons, List.all_nil, case4SourceBlock116RowsPart0Item0, case4SourceBlock116RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock116KeysPart0 :
    case4RowsForBlock116Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock116KeysPart0Item0 (case4BoolAndTrue case4SourceBlock116KeysPart0Item1 rfl))

theorem case4SourceBlock116Rows :
    case4RangeCheck case4ActualBlockRowsOK 116 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock116.all case4RowOk) = true
  exact case4SourceBlock116RowsPart0

theorem case4SourceBlock116Keys :
    case4RangeCheck case4ActualBlockKeysOK 116 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock116.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock116KeysPart0


theorem case4SourceBlock117Enum :
    case4RangeCheck case4RowBlockCheck 117 1 = true :=
  case4BoundedRows_check 117 (by decide +kernel)

private theorem case4SourceBlock117RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 117) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 117) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 117) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 117) case4BEntry217.2))) = true := by decide +kernel

theorem case4SourceBlock117RowsPart0Item0 : case4RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock117RowsPart0Item0_batch).1).1)
theorem case4SourceBlock117KeysPart0Item0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock117RowsPart0Item1 : case4RowOk ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock117RowsPart0Item0_batch).1).2)
theorem case4SourceBlock117KeysPart0Item1 : decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock117RowsPart0Item2 : case4RowOk ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock117RowsPart0Item0_batch).2).1)
theorem case4SourceBlock117KeysPart0Item2 : decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock117RowsPart0Item3 : case4RowOk ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock117RowsPart0Item0_batch).2).2)
theorem case4SourceBlock117KeysPart0Item3 : decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock117RowsPart0 : case4RowsForBlock117Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock117Part0, List.all_cons, List.all_nil, case4SourceBlock117RowsPart0Item0, case4SourceBlock117RowsPart0Item1, case4SourceBlock117RowsPart0Item2, case4SourceBlock117RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock117KeysPart0 :
    case4RowsForBlock117Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock117KeysPart0Item0 (case4BoolAndTrue case4SourceBlock117KeysPart0Item1 (case4BoolAndTrue case4SourceBlock117KeysPart0Item2 (case4BoolAndTrue case4SourceBlock117KeysPart0Item3 rfl))))

theorem case4SourceBlock117Rows :
    case4RangeCheck case4ActualBlockRowsOK 117 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock117.all case4RowOk) = true
  exact case4SourceBlock117RowsPart0

theorem case4SourceBlock117Keys :
    case4RangeCheck case4ActualBlockKeysOK 117 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock117.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock117KeysPart0


theorem case4SourceBlock118Enum :
    case4RangeCheck case4RowBlockCheck 118 1 = true :=
  case4BoundedRows_check 118 (by decide +kernel)

private theorem case4SourceBlock118RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry210.2) && ((sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry212.2))) && ((sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry213.2) && ((sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 118) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock118RowsPart0Item0 : case4RowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).1).1)
theorem case4SourceBlock118KeysPart0Item0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock118RowsPart0Item1 : case4RowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock118KeysPart0Item1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock118RowsPart0Item2 : case4RowOk ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock118KeysPart0Item2 : decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock118RowsPart0Item3 : case4RowOk ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).2).1)
theorem case4SourceBlock118KeysPart0Item3 : decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock118RowsPart0 : case4RowsForBlock118Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock118Part0, List.all_cons, List.all_nil, case4SourceBlock118RowsPart0Item0, case4SourceBlock118RowsPart0Item1, case4SourceBlock118RowsPart0Item2, case4SourceBlock118RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock118KeysPart0 :
    case4RowsForBlock118Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock118KeysPart0Item0 (case4BoolAndTrue case4SourceBlock118KeysPart0Item1 (case4BoolAndTrue case4SourceBlock118KeysPart0Item2 (case4BoolAndTrue case4SourceBlock118KeysPart0Item3 rfl))))

theorem case4SourceBlock118RowsPart1Item0 : case4RowOk ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock118KeysPart1Item0 : decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock118RowsPart1Item1 : case4RowOk ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock118RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock118KeysPart1Item1 : decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock118RowsPart1 : case4RowsForBlock118Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock118Part1, List.all_cons, List.all_nil, case4SourceBlock118RowsPart1Item0, case4SourceBlock118RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock118KeysPart1 :
    case4RowsForBlock118Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock118KeysPart1Item0 (case4BoolAndTrue case4SourceBlock118KeysPart1Item1 rfl))

theorem case4SourceBlock118Rows :
    case4RangeCheck case4ActualBlockRowsOK 118 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock118.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock118RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock118RowsPart0 p hp

theorem case4SourceBlock118Keys :
    case4RangeCheck case4ActualBlockKeysOK 118 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock118.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock118KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock118KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
