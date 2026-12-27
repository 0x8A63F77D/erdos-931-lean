module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock124Enum :
    case5RangeCheck case5RowBlockCheck 124 1 = true :=
  case5BoundedRows_check 124 (by decide +kernel)

private theorem case5SourceBlock124RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry264.2) && ((sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry266.2))) && ((sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry267.2) && ((sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 124) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock124RowsPart0Item0 : case5RowOk ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).1).1)
theorem case5SourceBlock124KeysPart0Item0 : decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock124RowsPart0Item1 : case5RowOk ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock124KeysPart0Item1 : decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock124RowsPart0Item2 : case5RowOk ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock124KeysPart0Item2 : decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock124RowsPart0Item3 : case5RowOk ((124,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).2).1)
theorem case5SourceBlock124KeysPart0Item3 : decide (((124,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock124RowsPart0 : case5RowsForBlock124Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock124Part0, List.all_cons, List.all_nil, case5SourceBlock124RowsPart0Item0, case5SourceBlock124RowsPart0Item1, case5SourceBlock124RowsPart0Item2, case5SourceBlock124RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock124KeysPart0 :
    case5RowsForBlock124Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock124KeysPart0Item0 (case5BoolAndTrue case5SourceBlock124KeysPart0Item1 (case5BoolAndTrue case5SourceBlock124KeysPart0Item2 (case5BoolAndTrue case5SourceBlock124KeysPart0Item3 rfl))))

theorem case5SourceBlock124RowsPart1Item0 : case5RowOk ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock124KeysPart1Item0 : decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock124RowsPart1Item1 : case5RowOk ((124,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((124,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock124RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock124KeysPart1Item1 : decide (((124,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((124,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock124RowsPart1 : case5RowsForBlock124Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock124Part1, List.all_cons, List.all_nil, case5SourceBlock124RowsPart1Item0, case5SourceBlock124RowsPart1Item1, Bool.true_and]

theorem case5SourceBlock124KeysPart1 :
    case5RowsForBlock124Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((124,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((124,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock124KeysPart1Item0 (case5BoolAndTrue case5SourceBlock124KeysPart1Item1 rfl))

theorem case5SourceBlock124Rows :
    case5RangeCheck case5ActualBlockRowsOK 124 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock124.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock124 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock124RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock124RowsPart0 p hp

theorem case5SourceBlock124Keys :
    case5RangeCheck case5ActualBlockKeysOK 124 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock124.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock124 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock124KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock124KeysPart0 p hp


theorem case5SourceBlock125Enum :
    case5RangeCheck case5RowBlockCheck 125 1 = true :=
  case5BoundedRows_check 125 (by decide +kernel)

private theorem case5SourceBlock125RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock125RowsPart0Item0 : case5RowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock125KeysPart0Item0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock125RowsPart0Item1 : case5RowOk ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock125KeysPart0Item1 : decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock125RowsPart0Item2 : case5RowOk ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock125KeysPart0Item2 : decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock125RowsPart0Item3 : case5RowOk ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock125KeysPart0Item3 : decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock125RowsPart0 : case5RowsForBlock125Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock125Part0, List.all_cons, List.all_nil, case5SourceBlock125RowsPart0Item0, case5SourceBlock125RowsPart0Item1, case5SourceBlock125RowsPart0Item2, case5SourceBlock125RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock125KeysPart0 :
    case5RowsForBlock125Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock125KeysPart0Item0 (case5BoolAndTrue case5SourceBlock125KeysPart0Item1 (case5BoolAndTrue case5SourceBlock125KeysPart0Item2 (case5BoolAndTrue case5SourceBlock125KeysPart0Item3 rfl))))

theorem case5SourceBlock125RowsPart1Item0 : case5RowOk ((125,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock125KeysPart1Item0 : decide (((125,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock125RowsPart1Item1 : case5RowOk ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock125KeysPart1Item1 : decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock125RowsPart1Item2 : case5RowOk ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock125KeysPart1Item2 : decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock125RowsPart1Item3 : case5RowOk ((125,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock125KeysPart1Item3 : decide (((125,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock125RowsPart1 : case5RowsForBlock125Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock125Part1, List.all_cons, List.all_nil, case5SourceBlock125RowsPart1Item0, case5SourceBlock125RowsPart1Item1, case5SourceBlock125RowsPart1Item2, case5SourceBlock125RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock125KeysPart1 :
    case5RowsForBlock125Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock125KeysPart1Item0 (case5BoolAndTrue case5SourceBlock125KeysPart1Item1 (case5BoolAndTrue case5SourceBlock125KeysPart1Item2 (case5BoolAndTrue case5SourceBlock125KeysPart1Item3 rfl))))

private theorem case5SourceBlock125RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry272.2) && ((sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 125) case5BEntry289.2))) = true := by decide +kernel

theorem case5SourceBlock125RowsPart2Item0 : case5RowOk ((125,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock125RowsPart2Item0_batch).1)
theorem case5SourceBlock125KeysPart2Item0 : decide (((125,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock125RowsPart2Item1 : case5RowOk ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart2Item0_batch).2).1)
theorem case5SourceBlock125KeysPart2Item1 : decide (((125,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock125RowsPart2Item2 : case5RowOk ((125,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((125,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock125RowsPart2Item0_batch).2).2)
theorem case5SourceBlock125KeysPart2Item2 : decide (((125,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((125,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock125RowsPart2 : case5RowsForBlock125Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock125Part2, List.all_cons, List.all_nil, case5SourceBlock125RowsPart2Item0, case5SourceBlock125RowsPart2Item1, case5SourceBlock125RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock125KeysPart2 :
    case5RowsForBlock125Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((125,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((125,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock125KeysPart2Item0 (case5BoolAndTrue case5SourceBlock125KeysPart2Item1 (case5BoolAndTrue case5SourceBlock125KeysPart2Item2 rfl)))

theorem case5SourceBlock125Rows :
    case5RangeCheck case5ActualBlockRowsOK 125 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock125.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock125RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock125RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock125RowsPart0 p hp

theorem case5SourceBlock125Keys :
    case5RangeCheck case5ActualBlockKeysOK 125 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock125.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock125 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock125KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock125KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock125KeysPart0 p hp


theorem case5SourceBlock126Enum :
    case5RangeCheck case5RowBlockCheck 126 1 = true :=
  case5BoundedRows_check 126 (by decide +kernel)

private theorem case5SourceBlock126RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry176.2) && ((sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry177.2) && (sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry178.2))) && (((sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry179.2) && (sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 126) case5BEntry212.2)))) = true := by decide +kernel

theorem case5SourceBlock126RowsPart0Item0 : case5RowOk ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).1).1)
theorem case5SourceBlock126KeysPart0Item0 : decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock126RowsPart0Item1 : case5RowOk ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock126KeysPart0Item1 : decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock126RowsPart0Item2 : case5RowOk ((126,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock126KeysPart0Item2 : decide (((126,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock126RowsPart0Item3 : case5RowOk ((126,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock126KeysPart0Item3 : decide (((126,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock126RowsPart0 : case5RowsForBlock126Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock126Part0, List.all_cons, List.all_nil, case5SourceBlock126RowsPart0Item0, case5SourceBlock126RowsPart0Item1, case5SourceBlock126RowsPart0Item2, case5SourceBlock126RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock126KeysPart0 :
    case5RowsForBlock126Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((126,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock126KeysPart0Item0 (case5BoolAndTrue case5SourceBlock126KeysPart0Item1 (case5BoolAndTrue case5SourceBlock126KeysPart0Item2 (case5BoolAndTrue case5SourceBlock126KeysPart0Item3 rfl))))

theorem case5SourceBlock126RowsPart1Item0 : case5RowOk ((126,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock126KeysPart1Item0 : decide (((126,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock126RowsPart1Item1 : case5RowOk ((126,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock126KeysPart1Item1 : decide (((126,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock126RowsPart1Item2 : case5RowOk ((126,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((126,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock126RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock126KeysPart1Item2 : decide (((126,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((126,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock126RowsPart1 : case5RowsForBlock126Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock126Part1, List.all_cons, List.all_nil, case5SourceBlock126RowsPart1Item0, case5SourceBlock126RowsPart1Item1, case5SourceBlock126RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock126KeysPart1 :
    case5RowsForBlock126Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((126,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((126,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((126,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock126KeysPart1Item0 (case5BoolAndTrue case5SourceBlock126KeysPart1Item1 (case5BoolAndTrue case5SourceBlock126KeysPart1Item2 rfl)))

theorem case5SourceBlock126Rows :
    case5RangeCheck case5ActualBlockRowsOK 126 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock126.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock126 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock126RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock126RowsPart0 p hp

theorem case5SourceBlock126Keys :
    case5RangeCheck case5ActualBlockKeysOK 126 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock126.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock126 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock126KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock126KeysPart0 p hp


theorem case5SourceBlock127Enum :
    case5RangeCheck case5RowBlockCheck 127 1 = true :=
  case5BoundedRows_check 127 (by decide +kernel)

private theorem case5SourceBlock127RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 127) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 127) case5BEntry177.2)) = true := by decide +kernel

theorem case5SourceBlock127RowsPart0Item0 : case5RowOk ((127,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((127,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock127RowsPart0Item0_batch).1)
theorem case5SourceBlock127KeysPart0Item0 : decide (((127,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((127,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock127RowsPart0Item1 : case5RowOk ((127,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((127,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock127RowsPart0Item0_batch).2)
theorem case5SourceBlock127KeysPart0Item1 : decide (((127,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((127,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock127RowsPart0 : case5RowsForBlock127Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock127Part0, List.all_cons, List.all_nil, case5SourceBlock127RowsPart0Item0, case5SourceBlock127RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock127KeysPart0 :
    case5RowsForBlock127Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((127,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((127,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock127KeysPart0Item0 (case5BoolAndTrue case5SourceBlock127KeysPart0Item1 rfl))

theorem case5SourceBlock127Rows :
    case5RangeCheck case5ActualBlockRowsOK 127 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock127.all case5RowOk) = true
  exact case5SourceBlock127RowsPart0

theorem case5SourceBlock127Keys :
    case5RangeCheck case5ActualBlockKeysOK 127 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock127.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock127KeysPart0


theorem case5SourceBlock128Enum :
    case5RangeCheck case5RowBlockCheck 128 1 = true :=
  case5BoundedRows_check 128 (by decide +kernel)

theorem case5SourceBlock128RowsPart0 : case5RowsForBlock128Part0.all case5RowOk = true := by simp [case5RowsForBlock128Part0]
theorem case5SourceBlock128KeysPart0 :
    case5RowsForBlock128Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock128Part0]

theorem case5SourceBlock128Rows :
    case5RangeCheck case5ActualBlockRowsOK 128 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock128.all case5RowOk) = true
  exact case5SourceBlock128RowsPart0

theorem case5SourceBlock128Keys :
    case5RangeCheck case5ActualBlockKeysOK 128 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock128.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock128KeysPart0


theorem case5SourceBlock129Enum :
    case5RangeCheck case5RowBlockCheck 129 1 = true :=
  case5BoundedRows_check 129 (by decide +kernel)

private theorem case5SourceBlock129RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 129) case5BEntry264.2) = true := by decide +kernel

theorem case5SourceBlock129RowsPart0Item0 : case5RowOk ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero case5SourceBlock129RowsPart0Item0_batch)
theorem case5SourceBlock129KeysPart0Item0 : decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((129,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock129RowsPart0 : case5RowsForBlock129Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock129Part0, List.all_cons, List.all_nil, case5SourceBlock129RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock129KeysPart0 :
    case5RowsForBlock129Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((129,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock129KeysPart0Item0 rfl)

theorem case5SourceBlock129Rows :
    case5RangeCheck case5ActualBlockRowsOK 129 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock129.all case5RowOk) = true
  exact case5SourceBlock129RowsPart0

theorem case5SourceBlock129Keys :
    case5RangeCheck case5ActualBlockKeysOK 129 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock129.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock129KeysPart0


theorem case5SourceBlock130Enum :
    case5RangeCheck case5RowBlockCheck 130 1 = true :=
  case5BoundedRows_check 130 (by decide +kernel)

private theorem case5SourceBlock130RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 130) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 130) case5BEntry265.2)) = true := by decide +kernel

theorem case5SourceBlock130RowsPart0Item0 : case5RowOk ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock130RowsPart0Item0_batch).1)
theorem case5SourceBlock130KeysPart0Item0 : decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((130,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock130RowsPart0Item1 : case5RowOk ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock130RowsPart0Item0_batch).2)
theorem case5SourceBlock130KeysPart0Item1 : decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((130,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock130RowsPart0 : case5RowsForBlock130Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock130Part0, List.all_cons, List.all_nil, case5SourceBlock130RowsPart0Item0, case5SourceBlock130RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock130KeysPart0 :
    case5RowsForBlock130Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((130,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((130,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock130KeysPart0Item0 (case5BoolAndTrue case5SourceBlock130KeysPart0Item1 rfl))

theorem case5SourceBlock130Rows :
    case5RangeCheck case5ActualBlockRowsOK 130 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock130.all case5RowOk) = true
  exact case5SourceBlock130RowsPart0

theorem case5SourceBlock130Keys :
    case5RangeCheck case5ActualBlockKeysOK 130 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock130.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock130KeysPart0


theorem case5SourceBlock131Enum :
    case5RangeCheck case5RowBlockCheck 131 1 = true :=
  case5BoundedRows_check 131 (by decide +kernel)

private theorem case5SourceBlock131RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 131) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 131) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 131) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 131) case5BEntry269.2))) = true := by decide +kernel

theorem case5SourceBlock131RowsPart0Item0 : case5RowOk ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock131RowsPart0Item0_batch).1).1)
theorem case5SourceBlock131KeysPart0Item0 : decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock131RowsPart0Item1 : case5RowOk ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock131RowsPart0Item0_batch).1).2)
theorem case5SourceBlock131KeysPart0Item1 : decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((131,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock131RowsPart0Item2 : case5RowOk ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock131RowsPart0Item0_batch).2).1)
theorem case5SourceBlock131KeysPart0Item2 : decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((131,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock131RowsPart0Item3 : case5RowOk ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock131RowsPart0Item0_batch).2).2)
theorem case5SourceBlock131KeysPart0Item3 : decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((131,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock131RowsPart0 : case5RowsForBlock131Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock131Part0, List.all_cons, List.all_nil, case5SourceBlock131RowsPart0Item0, case5SourceBlock131RowsPart0Item1, case5SourceBlock131RowsPart0Item2, case5SourceBlock131RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock131KeysPart0 :
    case5RowsForBlock131Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((131,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock131KeysPart0Item0 (case5BoolAndTrue case5SourceBlock131KeysPart0Item1 (case5BoolAndTrue case5SourceBlock131KeysPart0Item2 (case5BoolAndTrue case5SourceBlock131KeysPart0Item3 rfl))))

theorem case5SourceBlock131Rows :
    case5RangeCheck case5ActualBlockRowsOK 131 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock131.all case5RowOk) = true
  exact case5SourceBlock131RowsPart0

theorem case5SourceBlock131Keys :
    case5RangeCheck case5ActualBlockKeysOK 131 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock131.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock131KeysPart0


theorem case5SourceBlock132Enum :
    case5RangeCheck case5RowBlockCheck 132 1 = true :=
  case5BoundedRows_check 132 (by decide +kernel)

private theorem case5SourceBlock132RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry264.2) && ((sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry266.2))) && (((sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 132) case5BEntry288.2)))) = true := by decide +kernel

theorem case5SourceBlock132RowsPart0Item0 : case5RowOk ((132,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).1).1)
theorem case5SourceBlock132KeysPart0Item0 : decide (((132,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock132RowsPart0Item1 : case5RowOk ((132,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock132KeysPart0Item1 : decide (((132,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock132RowsPart0Item2 : case5RowOk ((132,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock132KeysPart0Item2 : decide (((132,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock132RowsPart0Item3 : case5RowOk ((132,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock132KeysPart0Item3 : decide (((132,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock132RowsPart0 : case5RowsForBlock132Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock132Part0, List.all_cons, List.all_nil, case5SourceBlock132RowsPart0Item0, case5SourceBlock132RowsPart0Item1, case5SourceBlock132RowsPart0Item2, case5SourceBlock132RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock132KeysPart0 :
    case5RowsForBlock132Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((132,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((132,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((132,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((132,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock132KeysPart0Item0 (case5BoolAndTrue case5SourceBlock132KeysPart0Item1 (case5BoolAndTrue case5SourceBlock132KeysPart0Item2 (case5BoolAndTrue case5SourceBlock132KeysPart0Item3 rfl))))

theorem case5SourceBlock132RowsPart1Item0 : case5RowOk ((132,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock132KeysPart1Item0 : decide (((132,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock132RowsPart1Item1 : case5RowOk ((132,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock132KeysPart1Item1 : decide (((132,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock132RowsPart1Item2 : case5RowOk ((132,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((132,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock132RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock132KeysPart1Item2 : decide (((132,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((132,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock132RowsPart1 : case5RowsForBlock132Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock132Part1, List.all_cons, List.all_nil, case5SourceBlock132RowsPart1Item0, case5SourceBlock132RowsPart1Item1, case5SourceBlock132RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock132KeysPart1 :
    case5RowsForBlock132Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((132,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((132,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((132,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock132KeysPart1Item0 (case5BoolAndTrue case5SourceBlock132KeysPart1Item1 (case5BoolAndTrue case5SourceBlock132KeysPart1Item2 rfl)))

theorem case5SourceBlock132Rows :
    case5RangeCheck case5ActualBlockRowsOK 132 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock132.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock132 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock132RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock132RowsPart0 p hp

theorem case5SourceBlock132Keys :
    case5RangeCheck case5ActualBlockKeysOK 132 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock132.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock132 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock132KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock132KeysPart0 p hp


theorem case5SourceBlock133Enum :
    case5RangeCheck case5RowBlockCheck 133 1 = true :=
  case5BoundedRows_check 133 (by decide +kernel)

private theorem case5SourceBlock133RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 133) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 133) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 133) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 133) case5BEntry187.2))) = true := by decide +kernel

theorem case5SourceBlock133RowsPart0Item0 : case5RowOk ((133,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((133,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock133RowsPart0Item0_batch).1).1)
theorem case5SourceBlock133KeysPart0Item0 : decide (((133,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((133,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock133RowsPart0Item1 : case5RowOk ((133,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((133,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock133RowsPart0Item0_batch).1).2)
theorem case5SourceBlock133KeysPart0Item1 : decide (((133,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((133,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock133RowsPart0Item2 : case5RowOk ((133,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((133,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock133RowsPart0Item0_batch).2).1)
theorem case5SourceBlock133KeysPart0Item2 : decide (((133,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((133,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock133RowsPart0Item3 : case5RowOk ((133,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((133,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock133RowsPart0Item0_batch).2).2)
theorem case5SourceBlock133KeysPart0Item3 : decide (((133,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((133,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock133RowsPart0 : case5RowsForBlock133Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock133Part0, List.all_cons, List.all_nil, case5SourceBlock133RowsPart0Item0, case5SourceBlock133RowsPart0Item1, case5SourceBlock133RowsPart0Item2, case5SourceBlock133RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock133KeysPart0 :
    case5RowsForBlock133Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((133,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((133,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((133,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((133,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock133KeysPart0Item0 (case5BoolAndTrue case5SourceBlock133KeysPart0Item1 (case5BoolAndTrue case5SourceBlock133KeysPart0Item2 (case5BoolAndTrue case5SourceBlock133KeysPart0Item3 rfl))))

theorem case5SourceBlock133Rows :
    case5RangeCheck case5ActualBlockRowsOK 133 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock133.all case5RowOk) = true
  exact case5SourceBlock133RowsPart0

theorem case5SourceBlock133Keys :
    case5RangeCheck case5ActualBlockKeysOK 133 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock133.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock133KeysPart0


theorem case5SourceBlock134Enum :
    case5RangeCheck case5RowBlockCheck 134 1 = true :=
  case5BoundedRows_check 134 (by decide +kernel)

private theorem case5SourceBlock134RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 134) case5BEntry176.2) = true := by decide +kernel

theorem case5SourceBlock134RowsPart0Item0 : case5RowOk ((134,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((134,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero case5SourceBlock134RowsPart0Item0_batch)
theorem case5SourceBlock134KeysPart0Item0 : decide (((134,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((134,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock134RowsPart0 : case5RowsForBlock134Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock134Part0, List.all_cons, List.all_nil, case5SourceBlock134RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock134KeysPart0 :
    case5RowsForBlock134Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((134,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock134KeysPart0Item0 rfl)

theorem case5SourceBlock134Rows :
    case5RangeCheck case5ActualBlockRowsOK 134 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock134.all case5RowOk) = true
  exact case5SourceBlock134RowsPart0

theorem case5SourceBlock134Keys :
    case5RangeCheck case5ActualBlockKeysOK 134 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock134.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock134KeysPart0


theorem case5SourceBlock135Enum :
    case5RangeCheck case5RowBlockCheck 135 1 = true :=
  case5BoundedRows_check 135 (by decide +kernel)

theorem case5SourceBlock135RowsPart0 : case5RowsForBlock135Part0.all case5RowOk = true := by simp [case5RowsForBlock135Part0]
theorem case5SourceBlock135KeysPart0 :
    case5RowsForBlock135Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock135Part0]

theorem case5SourceBlock135Rows :
    case5RangeCheck case5ActualBlockRowsOK 135 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock135.all case5RowOk) = true
  exact case5SourceBlock135RowsPart0

theorem case5SourceBlock135Keys :
    case5RangeCheck case5ActualBlockKeysOK 135 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock135.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock135KeysPart0


theorem case5SourceBlock136Enum :
    case5RangeCheck case5RowBlockCheck 136 1 = true :=
  case5BoundedRows_check 136 (by decide +kernel)

theorem case5SourceBlock136RowsPart0 : case5RowsForBlock136Part0.all case5RowOk = true := by simp [case5RowsForBlock136Part0]
theorem case5SourceBlock136KeysPart0 :
    case5RowsForBlock136Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  simp [case5RowsForBlock136Part0]

theorem case5SourceBlock136Rows :
    case5RangeCheck case5ActualBlockRowsOK 136 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock136.all case5RowOk) = true
  exact case5SourceBlock136RowsPart0

theorem case5SourceBlock136Keys :
    case5RangeCheck case5ActualBlockKeysOK 136 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock136.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock136KeysPart0


theorem case5SourceBlock137Enum :
    case5RangeCheck case5RowBlockCheck 137 1 = true :=
  case5BoundedRows_check 137 (by decide +kernel)

private theorem case5SourceBlock137RowsPart0Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 137) case5BEntry264.2) = true := by decide +kernel

theorem case5SourceBlock137RowsPart0Item0 : case5RowOk ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero case5SourceBlock137RowsPart0Item0_batch)
theorem case5SourceBlock137KeysPart0Item0 : decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((137,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock137RowsPart0 : case5RowsForBlock137Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock137Part0, List.all_cons, List.all_nil, case5SourceBlock137RowsPart0Item0, Bool.true_and]

theorem case5SourceBlock137KeysPart0 :
    case5RowsForBlock137Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((137,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock137KeysPart0Item0 rfl)

theorem case5SourceBlock137Rows :
    case5RangeCheck case5ActualBlockRowsOK 137 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock137.all case5RowOk) = true
  exact case5SourceBlock137RowsPart0

theorem case5SourceBlock137Keys :
    case5RangeCheck case5ActualBlockKeysOK 137 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock137.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock137KeysPart0


theorem case5SourceBlock138Enum :
    case5RangeCheck case5RowBlockCheck 138 1 = true :=
  case5BoundedRows_check 138 (by decide +kernel)

private theorem case5SourceBlock138RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 138) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 138) case5BEntry265.2)) = true := by decide +kernel

theorem case5SourceBlock138RowsPart0Item0 : case5RowOk ((138,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((138,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock138RowsPart0Item0_batch).1)
theorem case5SourceBlock138KeysPart0Item0 : decide (((138,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((138,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock138RowsPart0Item1 : case5RowOk ((138,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((138,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock138RowsPart0Item0_batch).2)
theorem case5SourceBlock138KeysPart0Item1 : decide (((138,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((138,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock138RowsPart0 : case5RowsForBlock138Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock138Part0, List.all_cons, List.all_nil, case5SourceBlock138RowsPart0Item0, case5SourceBlock138RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock138KeysPart0 :
    case5RowsForBlock138Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((138,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((138,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock138KeysPart0Item0 (case5BoolAndTrue case5SourceBlock138KeysPart0Item1 rfl))

theorem case5SourceBlock138Rows :
    case5RangeCheck case5ActualBlockRowsOK 138 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock138.all case5RowOk) = true
  exact case5SourceBlock138RowsPart0

theorem case5SourceBlock138Keys :
    case5RangeCheck case5ActualBlockKeysOK 138 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock138.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock138KeysPart0


theorem case5SourceBlock139Enum :
    case5RangeCheck case5RowBlockCheck 139 1 = true :=
  case5BoundedRows_check 139 (by decide +kernel)

private theorem case5SourceBlock139RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 139) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 139) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 139) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 139) case5BEntry269.2))) = true := by decide +kernel

theorem case5SourceBlock139RowsPart0Item0 : case5RowOk ((139,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((139,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock139RowsPart0Item0_batch).1).1)
theorem case5SourceBlock139KeysPart0Item0 : decide (((139,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((139,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock139RowsPart0Item1 : case5RowOk ((139,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((139,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock139RowsPart0Item0_batch).1).2)
theorem case5SourceBlock139KeysPart0Item1 : decide (((139,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((139,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock139RowsPart0Item2 : case5RowOk ((139,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((139,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock139RowsPart0Item0_batch).2).1)
theorem case5SourceBlock139KeysPart0Item2 : decide (((139,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((139,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock139RowsPart0Item3 : case5RowOk ((139,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((139,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock139RowsPart0Item0_batch).2).2)
theorem case5SourceBlock139KeysPart0Item3 : decide (((139,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((139,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock139RowsPart0 : case5RowsForBlock139Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock139Part0, List.all_cons, List.all_nil, case5SourceBlock139RowsPart0Item0, case5SourceBlock139RowsPart0Item1, case5SourceBlock139RowsPart0Item2, case5SourceBlock139RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock139KeysPart0 :
    case5RowsForBlock139Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((139,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((139,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((139,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((139,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock139KeysPart0Item0 (case5BoolAndTrue case5SourceBlock139KeysPart0Item1 (case5BoolAndTrue case5SourceBlock139KeysPart0Item2 (case5BoolAndTrue case5SourceBlock139KeysPart0Item3 rfl))))

theorem case5SourceBlock139Rows :
    case5RangeCheck case5ActualBlockRowsOK 139 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock139.all case5RowOk) = true
  exact case5SourceBlock139RowsPart0

theorem case5SourceBlock139Keys :
    case5RangeCheck case5ActualBlockKeysOK 139 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock139.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock139KeysPart0

end Conjectures.Erdos.P931.FourThree
