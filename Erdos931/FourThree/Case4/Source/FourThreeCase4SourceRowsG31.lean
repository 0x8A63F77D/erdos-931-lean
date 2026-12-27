module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowBoolCore
public import Erdos931.FourThree.Case4.Core.FourThreeCase4AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4SourceBlock119Enum :
    case4RangeCheck case4RowBlockCheck 119 1 = true :=
  case4BoundedRows_check 119 (by decide +kernel)

private theorem case4SourceBlock119RowsPart0Item0_batch :
    ((((sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry213.2))) && (((sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry214.2) && (sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry217.2)) && ((sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry218.2) && (sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry219.2)))) = true := by decide +kernel

theorem case4SourceBlock119RowsPart0Item0 : case4RowOk ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).1).1).1)
theorem case4SourceBlock119KeysPart0Item0 : decide (((119,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock119RowsPart0Item1 : case4RowOk ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).1).1).2)
theorem case4SourceBlock119KeysPart0Item1 : decide (((119,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock119RowsPart0Item2 : case4RowOk ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock119KeysPart0Item2 : decide (((119,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock119RowsPart0Item3 : case4RowOk ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock119KeysPart0Item3 : decide (((119,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock119RowsPart0 : case4RowsForBlock119Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock119Part0, List.all_cons, List.all_nil, case4SourceBlock119RowsPart0Item0, case4SourceBlock119RowsPart0Item1, case4SourceBlock119RowsPart0Item2, case4SourceBlock119RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock119KeysPart0 :
    case4RowsForBlock119Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock119KeysPart0Item0 (case4BoolAndTrue case4SourceBlock119KeysPart0Item1 (case4BoolAndTrue case4SourceBlock119KeysPart0Item2 (case4BoolAndTrue case4SourceBlock119KeysPart0Item3 rfl))))

theorem case4SourceBlock119RowsPart1Item0 : case4RowOk ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).2).1).1)
theorem case4SourceBlock119KeysPart1Item0 : decide (((119,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey) case4BEntry214 case4BEntryMem214 (by decide))

theorem case4SourceBlock119RowsPart1Item1 : case4RowOk ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).2).1).2)
theorem case4SourceBlock119KeysPart1Item1 : decide (((119,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock119RowsPart1Item2 : case4RowOk ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock119KeysPart1Item2 : decide (((119,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock119RowsPart1Item3 : case4RowOk ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock119RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock119KeysPart1Item3 : decide (((119,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey) case4BEntry219 case4BEntryMem219 (by decide))

theorem case4SourceBlock119RowsPart1 : case4RowsForBlock119Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock119Part1, List.all_cons, List.all_nil, case4SourceBlock119RowsPart1Item0, case4SourceBlock119RowsPart1Item1, case4SourceBlock119RowsPart1Item2, case4SourceBlock119RowsPart1Item3, Bool.true_and]

theorem case4SourceBlock119KeysPart1 :
    case4RowsForBlock119Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,4,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,1,2,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock119KeysPart1Item0 (case4BoolAndTrue case4SourceBlock119KeysPart1Item1 (case4BoolAndTrue case4SourceBlock119KeysPart1Item2 (case4BoolAndTrue case4SourceBlock119KeysPart1Item3 rfl))))

private theorem case4SourceBlock119RowsPart2Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry222.2) && (sparseRow (case4LookupBlock case4BlockCache 119) case4BEntry239.2)) = true := by decide +kernel

theorem case4SourceBlock119RowsPart2Item0 : case4RowOk ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock119RowsPart2Item0_batch).1)
theorem case4SourceBlock119KeysPart2Item0 : decide (((119,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey) case4BEntry222 case4BEntryMem222 (by decide))

theorem case4SourceBlock119RowsPart2Item1 : case4RowOk ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock119RowsPart2Item0_batch).2)
theorem case4SourceBlock119KeysPart2Item1 : decide (((119,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((119,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey) case4BEntry239 case4BEntryMem239 (by decide))

theorem case4SourceBlock119RowsPart2 : case4RowsForBlock119Part2.all case4RowOk = true := by
  simp only [case4RowsForBlock119Part2, List.all_cons, List.all_nil, case4SourceBlock119RowsPart2Item0, case4SourceBlock119RowsPart2Item1, Bool.true_and]

theorem case4SourceBlock119KeysPart2 :
    case4RowsForBlock119Part2.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,1,1,1,0,2⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((119,⟨3,1,1,2,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock119KeysPart2Item0 (case4BoolAndTrue case4SourceBlock119KeysPart2Item1 rfl))

theorem case4SourceBlock119Rows :
    case4RangeCheck case4ActualBlockRowsOK 119 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock119.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock119RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock119RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock119RowsPart0 p hp

theorem case4SourceBlock119Keys :
    case4RangeCheck case4ActualBlockKeysOK 119 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock119.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case4SourceBlock119KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock119KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock119KeysPart0 p hp


theorem case4SourceBlock120Enum :
    case4RangeCheck case4RowBlockCheck 120 1 = true :=
  case4BoundedRows_check 120 (by decide +kernel)

private theorem case4SourceBlock120RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 120) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 120) case4BEntry149.2)) && ((sparseRow (case4LookupBlock case4BlockCache 120) case4BEntry150.2) && (sparseRow (case4LookupBlock case4BlockCache 120) case4BEntry159.2))) = true := by decide +kernel

theorem case4SourceBlock120RowsPart0Item0 : case4RowOk ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock120RowsPart0Item0_batch).1).1)
theorem case4SourceBlock120KeysPart0Item0 : decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock120RowsPart0Item1 : case4RowOk ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock120RowsPart0Item0_batch).1).2)
theorem case4SourceBlock120KeysPart0Item1 : decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock120RowsPart0Item2 : case4RowOk ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock120RowsPart0Item0_batch).2).1)
theorem case4SourceBlock120KeysPart0Item2 : decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry150 case4BEntryMem150 (by decide))

theorem case4SourceBlock120RowsPart0Item3 : case4RowOk ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock120RowsPart0Item0_batch).2).2)
theorem case4SourceBlock120KeysPart0Item3 : decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry159 case4BEntryMem159 (by decide))

theorem case4SourceBlock120RowsPart0 : case4RowsForBlock120Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock120Part0, List.all_cons, List.all_nil, case4SourceBlock120RowsPart0Item0, case4SourceBlock120RowsPart0Item1, case4SourceBlock120RowsPart0Item2, case4SourceBlock120RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock120KeysPart0 :
    case4RowsForBlock120Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock120KeysPart0Item0 (case4BoolAndTrue case4SourceBlock120KeysPart0Item1 (case4BoolAndTrue case4SourceBlock120KeysPart0Item2 (case4BoolAndTrue case4SourceBlock120KeysPart0Item3 rfl))))

theorem case4SourceBlock120Rows :
    case4RangeCheck case4ActualBlockRowsOK 120 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock120.all case4RowOk) = true
  exact case4SourceBlock120RowsPart0

theorem case4SourceBlock120Keys :
    case4RangeCheck case4ActualBlockKeysOK 120 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock120.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock120KeysPart0


theorem case4SourceBlock121Enum :
    case4RangeCheck case4RowBlockCheck 121 1 = true :=
  case4BoundedRows_check 121 (by decide +kernel)

private theorem case4SourceBlock121RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 121) case4BEntry148.2) = true := by decide +kernel

theorem case4SourceBlock121RowsPart0Item0 : case4RowOk ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero case4SourceBlock121RowsPart0Item0_batch)
theorem case4SourceBlock121KeysPart0Item0 : decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock121RowsPart0 : case4RowsForBlock121Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock121Part0, List.all_cons, List.all_nil, case4SourceBlock121RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock121KeysPart0 :
    case4RowsForBlock121Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock121KeysPart0Item0 rfl)

theorem case4SourceBlock121Rows :
    case4RangeCheck case4ActualBlockRowsOK 121 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock121.all case4RowOk) = true
  exact case4SourceBlock121RowsPart0

theorem case4SourceBlock121Keys :
    case4RangeCheck case4ActualBlockKeysOK 121 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock121.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock121KeysPart0


theorem case4SourceBlock122Enum :
    case4RangeCheck case4RowBlockCheck 122 1 = true :=
  case4BoundedRows_check 122 (by decide +kernel)

private theorem case4SourceBlock122RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 122) case4BEntry210.2) = true := by decide +kernel

theorem case4SourceBlock122RowsPart0Item0 : case4RowOk ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero case4SourceBlock122RowsPart0Item0_batch)
theorem case4SourceBlock122KeysPart0Item0 : decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock122RowsPart0 : case4RowsForBlock122Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock122Part0, List.all_cons, List.all_nil, case4SourceBlock122RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock122KeysPart0 :
    case4RowsForBlock122Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock122KeysPart0Item0 rfl)

theorem case4SourceBlock122Rows :
    case4RangeCheck case4ActualBlockRowsOK 122 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock122.all case4RowOk) = true
  exact case4SourceBlock122RowsPart0

theorem case4SourceBlock122Keys :
    case4RangeCheck case4ActualBlockKeysOK 122 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock122.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock122KeysPart0


theorem case4SourceBlock123Enum :
    case4RangeCheck case4RowBlockCheck 123 1 = true :=
  case4BoundedRows_check 123 (by decide +kernel)

private theorem case4SourceBlock123RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 123) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 123) case4BEntry211.2)) = true := by decide +kernel

theorem case4SourceBlock123RowsPart0Item0 : case4RowOk ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock123RowsPart0Item0_batch).1)
theorem case4SourceBlock123KeysPart0Item0 : decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock123RowsPart0Item1 : case4RowOk ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock123RowsPart0Item0_batch).2)
theorem case4SourceBlock123KeysPart0Item1 : decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock123RowsPart0 : case4RowsForBlock123Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock123Part0, List.all_cons, List.all_nil, case4SourceBlock123RowsPart0Item0, case4SourceBlock123RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock123KeysPart0 :
    case4RowsForBlock123Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock123KeysPart0Item0 (case4BoolAndTrue case4SourceBlock123KeysPart0Item1 rfl))

theorem case4SourceBlock123Rows :
    case4RangeCheck case4ActualBlockRowsOK 123 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock123.all case4RowOk) = true
  exact case4SourceBlock123RowsPart0

theorem case4SourceBlock123Keys :
    case4RangeCheck case4ActualBlockKeysOK 123 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock123.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock123KeysPart0


theorem case4SourceBlock124Enum :
    case4RangeCheck case4RowBlockCheck 124 1 = true :=
  case4BoundedRows_check 124 (by decide +kernel)

private theorem case4SourceBlock124RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 124) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 124) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 124) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 124) case4BEntry217.2))) = true := by decide +kernel

theorem case4SourceBlock124RowsPart0Item0 : case4RowOk ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock124RowsPart0Item0_batch).1).1)
theorem case4SourceBlock124KeysPart0Item0 : decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock124RowsPart0Item1 : case4RowOk ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock124RowsPart0Item0_batch).1).2)
theorem case4SourceBlock124KeysPart0Item1 : decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock124RowsPart0Item2 : case4RowOk ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock124RowsPart0Item0_batch).2).1)
theorem case4SourceBlock124KeysPart0Item2 : decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock124RowsPart0Item3 : case4RowOk ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock124RowsPart0Item0_batch).2).2)
theorem case4SourceBlock124KeysPart0Item3 : decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock124RowsPart0 : case4RowsForBlock124Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock124Part0, List.all_cons, List.all_nil, case4SourceBlock124RowsPart0Item0, case4SourceBlock124RowsPart0Item1, case4SourceBlock124RowsPart0Item2, case4SourceBlock124RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock124KeysPart0 :
    case4RowsForBlock124Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock124KeysPart0Item0 (case4BoolAndTrue case4SourceBlock124KeysPart0Item1 (case4BoolAndTrue case4SourceBlock124KeysPart0Item2 (case4BoolAndTrue case4SourceBlock124KeysPart0Item3 rfl))))

theorem case4SourceBlock124Rows :
    case4RangeCheck case4ActualBlockRowsOK 124 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock124.all case4RowOk) = true
  exact case4SourceBlock124RowsPart0

theorem case4SourceBlock124Keys :
    case4RangeCheck case4ActualBlockKeysOK 124 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock124.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock124KeysPart0


theorem case4SourceBlock125Enum :
    case4RangeCheck case4RowBlockCheck 125 1 = true :=
  case4BoundedRows_check 125 (by decide +kernel)

private theorem case4SourceBlock125RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry210.2) && ((sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry211.2) && (sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry212.2))) && ((sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry213.2) && ((sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry217.2) && (sparseRow (case4LookupBlock case4BlockCache 125) case4BEntry218.2)))) = true := by decide +kernel

theorem case4SourceBlock125RowsPart0Item0 : case4RowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).1).1)
theorem case4SourceBlock125KeysPart0Item0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock125RowsPart0Item1 : case4RowOk ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).1).2).1)
theorem case4SourceBlock125KeysPart0Item1 : decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock125RowsPart0Item2 : case4RowOk ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).1).2).2)
theorem case4SourceBlock125KeysPart0Item2 : decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock125RowsPart0Item3 : case4RowOk ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).2).1)
theorem case4SourceBlock125KeysPart0Item3 : decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey) case4BEntry213 case4BEntryMem213 (by decide))

theorem case4SourceBlock125RowsPart0 : case4RowsForBlock125Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock125Part0, List.all_cons, List.all_nil, case4SourceBlock125RowsPart0Item0, case4SourceBlock125RowsPart0Item1, case4SourceBlock125RowsPart0Item2, case4SourceBlock125RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock125KeysPart0 :
    case4RowsForBlock125Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock125KeysPart0Item0 (case4BoolAndTrue case4SourceBlock125KeysPart0Item1 (case4BoolAndTrue case4SourceBlock125KeysPart0Item2 (case4BoolAndTrue case4SourceBlock125KeysPart0Item3 rfl))))

theorem case4SourceBlock125RowsPart1Item0 : case4RowOk ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).2).2).1)
theorem case4SourceBlock125KeysPart1Item0 : decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock125RowsPart1Item1 : case4RowOk ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case4SourceBlock125RowsPart0Item0_batch).2).2).2)
theorem case4SourceBlock125KeysPart1Item1 : decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey) case4BEntry218 case4BEntryMem218 (by decide))

theorem case4SourceBlock125RowsPart1 : case4RowsForBlock125Part1.all case4RowOk = true := by
  simp only [case4RowsForBlock125Part1, List.all_cons, List.all_nil, case4SourceBlock125RowsPart1Item0, case4SourceBlock125RowsPart1Item1, Bool.true_and]

theorem case4SourceBlock125KeysPart1 :
    case4RowsForBlock125Part1.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock125KeysPart1Item0 (case4BoolAndTrue case4SourceBlock125KeysPart1Item1 rfl))

theorem case4SourceBlock125Rows :
    case4RangeCheck case4ActualBlockRowsOK 125 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock125.all case4RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock125RowsPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock125RowsPart0 p hp

theorem case4SourceBlock125Keys :
    case4RangeCheck case4ActualBlockKeysOK 125 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock125.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case4RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case4SourceBlock125KeysPart1 p hPart1
  exact List.all_eq_true.mp case4SourceBlock125KeysPart0 p hp


theorem case4SourceBlock126Enum :
    case4RangeCheck case4RowBlockCheck 126 1 = true :=
  case4BoundedRows_check 126 (by decide +kernel)

private theorem case4SourceBlock126RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 126) case4BEntry148.2) && (sparseRow (case4LookupBlock case4BlockCache 126) case4BEntry149.2)) = true := by decide +kernel

theorem case4SourceBlock126RowsPart0Item0 : case4RowOk ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock126RowsPart0Item0_batch).1)
theorem case4SourceBlock126KeysPart0Item0 : decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock126RowsPart0Item1 : case4RowOk ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock126RowsPart0Item0_batch).2)
theorem case4SourceBlock126KeysPart0Item1 : decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry149 case4BEntryMem149 (by decide))

theorem case4SourceBlock126RowsPart0 : case4RowsForBlock126Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock126Part0, List.all_cons, List.all_nil, case4SourceBlock126RowsPart0Item0, case4SourceBlock126RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock126KeysPart0 :
    case4RowsForBlock126Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock126KeysPart0Item0 (case4BoolAndTrue case4SourceBlock126KeysPart0Item1 rfl))

theorem case4SourceBlock126Rows :
    case4RangeCheck case4ActualBlockRowsOK 126 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock126.all case4RowOk) = true
  exact case4SourceBlock126RowsPart0

theorem case4SourceBlock126Keys :
    case4RangeCheck case4ActualBlockKeysOK 126 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock126.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock126KeysPart0


theorem case4SourceBlock127Enum :
    case4RangeCheck case4RowBlockCheck 127 1 = true :=
  case4BoundedRows_check 127 (by decide +kernel)

theorem case4SourceBlock127RowsPart0 : case4RowsForBlock127Part0.all case4RowOk = true := by simp [case4RowsForBlock127Part0]
theorem case4SourceBlock127KeysPart0 :
    case4RowsForBlock127Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock127Part0]

theorem case4SourceBlock127Rows :
    case4RangeCheck case4ActualBlockRowsOK 127 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock127.all case4RowOk) = true
  exact case4SourceBlock127RowsPart0

theorem case4SourceBlock127Keys :
    case4RangeCheck case4ActualBlockKeysOK 127 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock127.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock127KeysPart0


theorem case4SourceBlock128Enum :
    case4RangeCheck case4RowBlockCheck 128 1 = true :=
  case4BoundedRows_check 128 (by decide +kernel)

theorem case4SourceBlock128RowsPart0 : case4RowsForBlock128Part0.all case4RowOk = true := by simp [case4RowsForBlock128Part0]
theorem case4SourceBlock128KeysPart0 :
    case4RowsForBlock128Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock128Part0]

theorem case4SourceBlock128Rows :
    case4RangeCheck case4ActualBlockRowsOK 128 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock128.all case4RowOk) = true
  exact case4SourceBlock128RowsPart0

theorem case4SourceBlock128Keys :
    case4RangeCheck case4ActualBlockKeysOK 128 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock128.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock128KeysPart0


theorem case4SourceBlock129Enum :
    case4RangeCheck case4RowBlockCheck 129 1 = true :=
  case4BoundedRows_check 129 (by decide +kernel)

private theorem case4SourceBlock129RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 129) case4BEntry210.2) = true := by decide +kernel

theorem case4SourceBlock129RowsPart0Item0 : case4RowOk ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero case4SourceBlock129RowsPart0Item0_batch)
theorem case4SourceBlock129KeysPart0Item0 : decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock129RowsPart0 : case4RowsForBlock129Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock129Part0, List.all_cons, List.all_nil, case4SourceBlock129RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock129KeysPart0 :
    case4RowsForBlock129Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock129KeysPart0Item0 rfl)

theorem case4SourceBlock129Rows :
    case4RangeCheck case4ActualBlockRowsOK 129 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock129.all case4RowOk) = true
  exact case4SourceBlock129RowsPart0

theorem case4SourceBlock129Keys :
    case4RangeCheck case4ActualBlockKeysOK 129 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock129.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock129KeysPart0


theorem case4SourceBlock130Enum :
    case4RangeCheck case4RowBlockCheck 130 1 = true :=
  case4BoundedRows_check 130 (by decide +kernel)

private theorem case4SourceBlock130RowsPart0Item0_batch :
    ((sparseRow (case4LookupBlock case4BlockCache 130) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 130) case4BEntry211.2)) = true := by decide +kernel

theorem case4SourceBlock130RowsPart0Item0 : case4RowOk ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock130RowsPart0Item0_batch).1)
theorem case4SourceBlock130KeysPart0Item0 : decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock130RowsPart0Item1 : case4RowOk ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split case4SourceBlock130RowsPart0Item0_batch).2)
theorem case4SourceBlock130KeysPart0Item1 : decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock130RowsPart0 : case4RowsForBlock130Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock130Part0, List.all_cons, List.all_nil, case4SourceBlock130RowsPart0Item0, case4SourceBlock130RowsPart0Item1, Bool.true_and]

theorem case4SourceBlock130KeysPart0 :
    case4RowsForBlock130Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)) = true
  exact (case4BoolAndTrue case4SourceBlock130KeysPart0Item0 (case4BoolAndTrue case4SourceBlock130KeysPart0Item1 rfl))

theorem case4SourceBlock130Rows :
    case4RangeCheck case4ActualBlockRowsOK 130 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock130.all case4RowOk) = true
  exact case4SourceBlock130RowsPart0

theorem case4SourceBlock130Keys :
    case4RangeCheck case4ActualBlockKeysOK 130 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock130.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock130KeysPart0


theorem case4SourceBlock131Enum :
    case4RangeCheck case4RowBlockCheck 131 1 = true :=
  case4BoundedRows_check 131 (by decide +kernel)

private theorem case4SourceBlock131RowsPart0Item0_batch :
    (((sparseRow (case4LookupBlock case4BlockCache 131) case4BEntry210.2) && (sparseRow (case4LookupBlock case4BlockCache 131) case4BEntry211.2)) && ((sparseRow (case4LookupBlock case4BlockCache 131) case4BEntry212.2) && (sparseRow (case4LookupBlock case4BlockCache 131) case4BEntry217.2))) = true := by decide +kernel

theorem case4SourceBlock131RowsPart0Item0 : case4RowOk ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock131RowsPart0Item0_batch).1).1)
theorem case4SourceBlock131KeysPart0Item0 : decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry210 case4BEntryMem210 (by decide))

theorem case4SourceBlock131RowsPart0Item1 : case4RowOk ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock131RowsPart0Item0_batch).1).2)
theorem case4SourceBlock131KeysPart0Item1 : decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey) case4BEntry211 case4BEntryMem211 (by decide))

theorem case4SourceBlock131RowsPart0Item2 : case4RowOk ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock131RowsPart0Item0_batch).2).1)
theorem case4SourceBlock131KeysPart0Item2 : decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey) case4BEntry212 case4BEntryMem212 (by decide))

theorem case4SourceBlock131RowsPart0Item3 : case4RowOk ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case4SourceBlock131RowsPart0Item0_batch).2).2)
theorem case4SourceBlock131KeysPart0Item3 : decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey) case4BEntry217 case4BEntryMem217 (by decide))

theorem case4SourceBlock131RowsPart0 : case4RowsForBlock131Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock131Part0, List.all_cons, List.all_nil, case4SourceBlock131RowsPart0Item0, case4SourceBlock131RowsPart0Item1, case4SourceBlock131RowsPart0Item2, case4SourceBlock131RowsPart0Item3, Bool.true_and]

theorem case4SourceBlock131KeysPart0 :
    case4RowsForBlock131Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true)))) = true
  exact (case4BoolAndTrue case4SourceBlock131KeysPart0Item0 (case4BoolAndTrue case4SourceBlock131KeysPart0Item1 (case4BoolAndTrue case4SourceBlock131KeysPart0Item2 (case4BoolAndTrue case4SourceBlock131KeysPart0Item3 rfl))))

theorem case4SourceBlock131Rows :
    case4RangeCheck case4ActualBlockRowsOK 131 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock131.all case4RowOk) = true
  exact case4SourceBlock131RowsPart0

theorem case4SourceBlock131Keys :
    case4RangeCheck case4ActualBlockKeysOK 131 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock131.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock131KeysPart0


theorem case4SourceBlock132Enum :
    case4RangeCheck case4RowBlockCheck 132 1 = true :=
  case4BoundedRows_check 132 (by decide +kernel)

private theorem case4SourceBlock132RowsPart0Item0_batch :
    (sparseRow (case4LookupBlock case4BlockCache 132) case4BEntry148.2) = true := by decide +kernel

theorem case4SourceBlock132RowsPart0Item0 : case4RowOk ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) = true :=
  case4RowOK_of_entry ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148
    (by decide) (sparseRow_zero case4SourceBlock132RowsPart0Item0_batch)
theorem case4SourceBlock132KeysPart0Item0 : decide (((132,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) = true :=
  decide_eq_true (case4RowKeyMem_of_entry ((132,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey) case4BEntry148 case4BEntryMem148 (by decide))

theorem case4SourceBlock132RowsPart0 : case4RowsForBlock132Part0.all case4RowOk = true := by
  simp only [case4RowsForBlock132Part0, List.all_cons, List.all_nil, case4SourceBlock132RowsPart0Item0, Bool.true_and]

theorem case4SourceBlock132KeysPart0 :
    case4RowsForBlock132Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  change (decide (((132,⟨3,0,1,1,0,0⟩) : ℕ × Case4RowKey).2 ∈ case4BTable.map Prod.fst) && true) = true
  exact (case4BoolAndTrue case4SourceBlock132KeysPart0Item0 rfl)

theorem case4SourceBlock132Rows :
    case4RangeCheck case4ActualBlockRowsOK 132 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock132.all case4RowOk) = true
  exact case4SourceBlock132RowsPart0

theorem case4SourceBlock132Keys :
    case4RangeCheck case4ActualBlockKeysOK 132 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock132.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock132KeysPart0


theorem case4SourceBlock133Enum :
    case4RangeCheck case4RowBlockCheck 133 1 = true :=
  case4BoundedRows_check 133 (by decide +kernel)

theorem case4SourceBlock133RowsPart0 : case4RowsForBlock133Part0.all case4RowOk = true := by simp [case4RowsForBlock133Part0]
theorem case4SourceBlock133KeysPart0 :
    case4RowsForBlock133Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock133Part0]

theorem case4SourceBlock133Rows :
    case4RangeCheck case4ActualBlockRowsOK 133 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock133.all case4RowOk) = true
  exact case4SourceBlock133RowsPart0

theorem case4SourceBlock133Keys :
    case4RangeCheck case4ActualBlockKeysOK 133 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock133.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock133KeysPart0


theorem case4SourceBlock134Enum :
    case4RangeCheck case4RowBlockCheck 134 1 = true :=
  case4BoundedRows_check 134 (by decide +kernel)

theorem case4SourceBlock134RowsPart0 : case4RowsForBlock134Part0.all case4RowOk = true := by simp [case4RowsForBlock134Part0]
theorem case4SourceBlock134KeysPart0 :
    case4RowsForBlock134Part0.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true := by
  simp [case4RowsForBlock134Part0]

theorem case4SourceBlock134Rows :
    case4RangeCheck case4ActualBlockRowsOK 134 1 = true := by
  apply case4RangeCheck_one
  change (case4RowsForBlock134.all case4RowOk) = true
  exact case4SourceBlock134RowsPart0

theorem case4SourceBlock134Keys :
    case4RangeCheck case4ActualBlockKeysOK 134 1 = true := by
  apply case4RangeCheck_one
  change case4RowsForBlock134.all (fun p => decide (p.2 ∈ case4BTable.map Prod.fst)) = true
  exact case4SourceBlock134KeysPart0

end Conjectures.Erdos.P931.FourThree
