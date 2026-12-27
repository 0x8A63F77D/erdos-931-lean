module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock104Enum :
    case5RangeCheck case5RowBlockCheck 104 1 = true :=
  case5BoundedRows_check 104 (by decide +kernel)

private theorem case5SourceBlock104RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock104RowsPart0Item0 : case5RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock104KeysPart0Item0 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock104RowsPart0Item1 : case5RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock104KeysPart0Item1 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock104RowsPart0Item2 : case5RowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock104KeysPart0Item2 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock104RowsPart0Item3 : case5RowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock104KeysPart0Item3 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock104RowsPart0 : case5RowsForBlock104Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part0, List.all_cons, List.all_nil, case5SourceBlock104RowsPart0Item0, case5SourceBlock104RowsPart0Item1, case5SourceBlock104RowsPart0Item2, case5SourceBlock104RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart0 :
    case5RowsForBlock104Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart0Item0 (case5BoolAndTrue case5SourceBlock104KeysPart0Item1 (case5BoolAndTrue case5SourceBlock104KeysPart0Item2 (case5BoolAndTrue case5SourceBlock104KeysPart0Item3 rfl))))

theorem case5SourceBlock104RowsPart1Item0 : case5RowOk ((104,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock104KeysPart1Item0 : decide (((104,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock104RowsPart1Item1 : case5RowOk ((104,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock104KeysPart1Item1 : decide (((104,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock104RowsPart1Item2 : case5RowOk ((104,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock104KeysPart1Item2 : decide (((104,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock104RowsPart1Item3 : case5RowOk ((104,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock104KeysPart1Item3 : decide (((104,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock104RowsPart1 : case5RowsForBlock104Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part1, List.all_cons, List.all_nil, case5SourceBlock104RowsPart1Item0, case5SourceBlock104RowsPart1Item1, case5SourceBlock104RowsPart1Item2, case5SourceBlock104RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart1 :
    case5RowsForBlock104Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart1Item0 (case5BoolAndTrue case5SourceBlock104KeysPart1Item1 (case5BoolAndTrue case5SourceBlock104KeysPart1Item2 (case5BoolAndTrue case5SourceBlock104KeysPart1Item3 rfl))))

private theorem case5SourceBlock104RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry270.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry275.2))) && (((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry285.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry276.2)))) = true := by decide +kernel

theorem case5SourceBlock104RowsPart2Item0 : case5RowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock104KeysPart2Item0 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock104RowsPart2Item1 : case5RowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock104KeysPart2Item1 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock104RowsPart2Item2 : case5RowOk ((104,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock104KeysPart2Item2 : decide (((104,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock104RowsPart2Item3 : case5RowOk ((104,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock104KeysPart2Item3 : decide (((104,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock104RowsPart2 : case5RowsForBlock104Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part2, List.all_cons, List.all_nil, case5SourceBlock104RowsPart2Item0, case5SourceBlock104RowsPart2Item1, case5SourceBlock104RowsPart2Item2, case5SourceBlock104RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart2 :
    case5RowsForBlock104Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart2Item0 (case5BoolAndTrue case5SourceBlock104KeysPart2Item1 (case5BoolAndTrue case5SourceBlock104KeysPart2Item2 (case5BoolAndTrue case5SourceBlock104KeysPart2Item3 rfl))))

theorem case5SourceBlock104RowsPart3Item0 : case5RowOk ((104,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock104KeysPart3Item0 : decide (((104,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock104RowsPart3Item1 : case5RowOk ((104,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock104KeysPart3Item1 : decide (((104,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock104RowsPart3Item2 : case5RowOk ((104,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock104KeysPart3Item2 : decide (((104,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock104RowsPart3Item3 : case5RowOk ((104,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock104KeysPart3Item3 : decide (((104,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock104RowsPart3 : case5RowsForBlock104Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part3, List.all_cons, List.all_nil, case5SourceBlock104RowsPart3Item0, case5SourceBlock104RowsPart3Item1, case5SourceBlock104RowsPart3Item2, case5SourceBlock104RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart3 :
    case5RowsForBlock104Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart3Item0 (case5BoolAndTrue case5SourceBlock104KeysPart3Item1 (case5BoolAndTrue case5SourceBlock104KeysPart3Item2 (case5BoolAndTrue case5SourceBlock104KeysPart3Item3 rfl))))

private theorem case5SourceBlock104RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry286.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry287.2))) && (((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry289.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry298.2)))) = true := by decide +kernel

theorem case5SourceBlock104RowsPart4Item0 : case5RowOk ((104,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock104KeysPart4Item0 : decide (((104,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock104RowsPart4Item1 : case5RowOk ((104,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock104KeysPart4Item1 : decide (((104,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock104RowsPart4Item2 : case5RowOk ((104,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock104KeysPart4Item2 : decide (((104,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock104RowsPart4Item3 : case5RowOk ((104,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock104KeysPart4Item3 : decide (((104,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock104RowsPart4 : case5RowsForBlock104Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part4, List.all_cons, List.all_nil, case5SourceBlock104RowsPart4Item0, case5SourceBlock104RowsPart4Item1, case5SourceBlock104RowsPart4Item2, case5SourceBlock104RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart4 :
    case5RowsForBlock104Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart4Item0 (case5BoolAndTrue case5SourceBlock104KeysPart4Item1 (case5BoolAndTrue case5SourceBlock104KeysPart4Item2 (case5BoolAndTrue case5SourceBlock104KeysPart4Item3 rfl))))

theorem case5SourceBlock104RowsPart5Item0 : case5RowOk ((104,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock104KeysPart5Item0 : decide (((104,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock104RowsPart5Item1 : case5RowOk ((104,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock104KeysPart5Item1 : decide (((104,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock104RowsPart5Item2 : case5RowOk ((104,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock104KeysPart5Item2 : decide (((104,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock104RowsPart5Item3 : case5RowOk ((104,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock104KeysPart5Item3 : decide (((104,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock104RowsPart5 : case5RowsForBlock104Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part5, List.all_cons, List.all_nil, case5SourceBlock104RowsPart5Item0, case5SourceBlock104RowsPart5Item1, case5SourceBlock104RowsPart5Item2, case5SourceBlock104RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart5 :
    case5RowsForBlock104Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart5Item0 (case5BoolAndTrue case5SourceBlock104KeysPart5Item1 (case5BoolAndTrue case5SourceBlock104KeysPart5Item2 (case5BoolAndTrue case5SourceBlock104KeysPart5Item3 rfl))))

private theorem case5SourceBlock104RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry310.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry299.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry312.2))) && (((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry314.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry316.2)) && ((sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry317.2) && (sparseRow (case5LookupBlock case5BlockCache 104) case5BEntry273.2)))) = true := by decide +kernel

theorem case5SourceBlock104RowsPart6Item0 : case5RowOk ((104,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock104KeysPart6Item0 : decide (((104,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock104RowsPart6Item1 : case5RowOk ((104,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock104KeysPart6Item1 : decide (((104,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock104RowsPart6Item2 : case5RowOk ((104,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock104KeysPart6Item2 : decide (((104,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock104RowsPart6Item3 : case5RowOk ((104,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock104KeysPart6Item3 : decide (((104,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock104RowsPart6 : case5RowsForBlock104Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part6, List.all_cons, List.all_nil, case5SourceBlock104RowsPart6Item0, case5SourceBlock104RowsPart6Item1, case5SourceBlock104RowsPart6Item2, case5SourceBlock104RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart6 :
    case5RowsForBlock104Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart6Item0 (case5BoolAndTrue case5SourceBlock104KeysPart6Item1 (case5BoolAndTrue case5SourceBlock104KeysPart6Item2 (case5BoolAndTrue case5SourceBlock104KeysPart6Item3 rfl))))

theorem case5SourceBlock104RowsPart7Item0 : case5RowOk ((104,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock104KeysPart7Item0 : decide (((104,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock104RowsPart7Item1 : case5RowOk ((104,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock104KeysPart7Item1 : decide (((104,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock104RowsPart7Item2 : case5RowOk ((104,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock104KeysPart7Item2 : decide (((104,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317 (by decide))

theorem case5SourceBlock104RowsPart7Item3 : case5RowOk ((104,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((104,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock104RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock104KeysPart7Item3 : decide (((104,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((104,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock104RowsPart7 : case5RowsForBlock104Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock104Part7, List.all_cons, List.all_nil, case5SourceBlock104RowsPart7Item0, case5SourceBlock104RowsPart7Item1, case5SourceBlock104RowsPart7Item2, case5SourceBlock104RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock104KeysPart7 :
    case5RowsForBlock104Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((104,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((104,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock104KeysPart7Item0 (case5BoolAndTrue case5SourceBlock104KeysPart7Item1 (case5BoolAndTrue case5SourceBlock104KeysPart7Item2 (case5BoolAndTrue case5SourceBlock104KeysPart7Item3 rfl))))

theorem case5SourceBlock104Rows :
    case5RangeCheck case5ActualBlockRowsOK 104 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock104.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock104RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock104RowsPart0 p hp

theorem case5SourceBlock104Keys :
    case5RangeCheck case5ActualBlockKeysOK 104 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock104.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock104 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock104KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock104KeysPart0 p hp


theorem case5SourceBlock105Enum :
    case5RangeCheck case5RowBlockCheck 105 1 = true :=
  case5BoundedRows_check 105 (by decide +kernel)

private theorem case5SourceBlock105RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry187.2)))) = true := by decide +kernel

theorem case5SourceBlock105RowsPart0Item0 : case5RowOk ((105,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock105KeysPart0Item0 : decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock105RowsPart0Item1 : case5RowOk ((105,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock105KeysPart0Item1 : decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock105RowsPart0Item2 : case5RowOk ((105,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock105KeysPart0Item2 : decide (((105,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock105RowsPart0Item3 : case5RowOk ((105,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock105KeysPart0Item3 : decide (((105,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock105RowsPart0 : case5RowsForBlock105Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part0, List.all_cons, List.all_nil, case5SourceBlock105RowsPart0Item0, case5SourceBlock105RowsPart0Item1, case5SourceBlock105RowsPart0Item2, case5SourceBlock105RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart0 :
    case5RowsForBlock105Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart0Item0 (case5BoolAndTrue case5SourceBlock105KeysPart0Item1 (case5BoolAndTrue case5SourceBlock105KeysPart0Item2 (case5BoolAndTrue case5SourceBlock105KeysPart0Item3 rfl))))

theorem case5SourceBlock105RowsPart1Item0 : case5RowOk ((105,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock105KeysPart1Item0 : decide (((105,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock105RowsPart1Item1 : case5RowOk ((105,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock105KeysPart1Item1 : decide (((105,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock105RowsPart1Item2 : case5RowOk ((105,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock105KeysPart1Item2 : decide (((105,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock105RowsPart1Item3 : case5RowOk ((105,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock105KeysPart1Item3 : decide (((105,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock105RowsPart1 : case5RowsForBlock105Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part1, List.all_cons, List.all_nil, case5SourceBlock105RowsPart1Item0, case5SourceBlock105RowsPart1Item1, case5SourceBlock105RowsPart1Item2, case5SourceBlock105RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart1 :
    case5RowsForBlock105Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart1Item0 (case5BoolAndTrue case5SourceBlock105KeysPart1Item1 (case5BoolAndTrue case5SourceBlock105KeysPart1Item2 (case5BoolAndTrue case5SourceBlock105KeysPart1Item3 rfl))))

private theorem case5SourceBlock105RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry189.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry191.2))) && (((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry203.2)))) = true := by decide +kernel

theorem case5SourceBlock105RowsPart2Item0 : case5RowOk ((105,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock105KeysPart2Item0 : decide (((105,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock105RowsPart2Item1 : case5RowOk ((105,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock105KeysPart2Item1 : decide (((105,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock105RowsPart2Item2 : case5RowOk ((105,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock105KeysPart2Item2 : decide (((105,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock105RowsPart2Item3 : case5RowOk ((105,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock105KeysPart2Item3 : decide (((105,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock105RowsPart2 : case5RowsForBlock105Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part2, List.all_cons, List.all_nil, case5SourceBlock105RowsPart2Item0, case5SourceBlock105RowsPart2Item1, case5SourceBlock105RowsPart2Item2, case5SourceBlock105RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart2 :
    case5RowsForBlock105Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart2Item0 (case5BoolAndTrue case5SourceBlock105KeysPart2Item1 (case5BoolAndTrue case5SourceBlock105KeysPart2Item2 (case5BoolAndTrue case5SourceBlock105KeysPart2Item3 rfl))))

theorem case5SourceBlock105RowsPart3Item0 : case5RowOk ((105,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock105KeysPart3Item0 : decide (((105,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock105RowsPart3Item1 : case5RowOk ((105,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock105KeysPart3Item1 : decide (((105,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock105RowsPart3Item2 : case5RowOk ((105,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock105KeysPart3Item2 : decide (((105,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock105RowsPart3Item3 : case5RowOk ((105,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock105KeysPart3Item3 : decide (((105,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock105RowsPart3 : case5RowsForBlock105Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part3, List.all_cons, List.all_nil, case5SourceBlock105RowsPart3Item0, case5SourceBlock105RowsPart3Item1, case5SourceBlock105RowsPart3Item2, case5SourceBlock105RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart3 :
    case5RowsForBlock105Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart3Item0 (case5BoolAndTrue case5SourceBlock105KeysPart3Item1 (case5BoolAndTrue case5SourceBlock105KeysPart3Item2 (case5BoolAndTrue case5SourceBlock105KeysPart3Item3 rfl))))

private theorem case5SourceBlock105RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry215.2))) && (((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry220.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry221.2)) && ((sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry232.2) && (sparseRow (case5LookupBlock case5BlockCache 105) case5BEntry264.2)))) = true := by decide +kernel

theorem case5SourceBlock105RowsPart4Item0 : case5RowOk ((105,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock105KeysPart4Item0 : decide (((105,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock105RowsPart4Item1 : case5RowOk ((105,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock105KeysPart4Item1 : decide (((105,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock105RowsPart4Item2 : case5RowOk ((105,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock105KeysPart4Item2 : decide (((105,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock105RowsPart4Item3 : case5RowOk ((105,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock105KeysPart4Item3 : decide (((105,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock105RowsPart4 : case5RowsForBlock105Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part4, List.all_cons, List.all_nil, case5SourceBlock105RowsPart4Item0, case5SourceBlock105RowsPart4Item1, case5SourceBlock105RowsPart4Item2, case5SourceBlock105RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart4 :
    case5RowsForBlock105Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart4Item0 (case5BoolAndTrue case5SourceBlock105KeysPart4Item1 (case5BoolAndTrue case5SourceBlock105KeysPart4Item2 (case5BoolAndTrue case5SourceBlock105KeysPart4Item3 rfl))))

theorem case5SourceBlock105RowsPart5Item0 : case5RowOk ((105,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock105KeysPart5Item0 : decide (((105,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock105RowsPart5Item1 : case5RowOk ((105,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock105KeysPart5Item1 : decide (((105,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock105RowsPart5Item2 : case5RowOk ((105,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock105KeysPart5Item2 : decide (((105,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232 (by decide))

theorem case5SourceBlock105RowsPart5Item3 : case5RowOk ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock105RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock105KeysPart5Item3 : decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((105,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock105RowsPart5 : case5RowsForBlock105Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock105Part5, List.all_cons, List.all_nil, case5SourceBlock105RowsPart5Item0, case5SourceBlock105RowsPart5Item1, case5SourceBlock105RowsPart5Item2, case5SourceBlock105RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock105KeysPart5 :
    case5RowsForBlock105Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((105,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((105,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock105KeysPart5Item0 (case5BoolAndTrue case5SourceBlock105KeysPart5Item1 (case5BoolAndTrue case5SourceBlock105KeysPart5Item2 (case5BoolAndTrue case5SourceBlock105KeysPart5Item3 rfl))))

theorem case5SourceBlock105Rows :
    case5RangeCheck case5ActualBlockRowsOK 105 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock105.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock105RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock105RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock105RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock105RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock105RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock105RowsPart0 p hp

theorem case5SourceBlock105Keys :
    case5RangeCheck case5ActualBlockKeysOK 105 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock105.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock105 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock105KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock105KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock105KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock105KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock105KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock105KeysPart0 p hp


theorem case5SourceBlock106Enum :
    case5RangeCheck case5RowBlockCheck 106 1 = true :=
  case5BoundedRows_check 106 (by decide +kernel)

private theorem case5SourceBlock106RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry189.2)))) = true := by decide +kernel

theorem case5SourceBlock106RowsPart0Item0 : case5RowOk ((106,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock106KeysPart0Item0 : decide (((106,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock106RowsPart0Item1 : case5RowOk ((106,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock106KeysPart0Item1 : decide (((106,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock106RowsPart0Item2 : case5RowOk ((106,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock106KeysPart0Item2 : decide (((106,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock106RowsPart0Item3 : case5RowOk ((106,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock106KeysPart0Item3 : decide (((106,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock106RowsPart0 : case5RowsForBlock106Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock106Part0, List.all_cons, List.all_nil, case5SourceBlock106RowsPart0Item0, case5SourceBlock106RowsPart0Item1, case5SourceBlock106RowsPart0Item2, case5SourceBlock106RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock106KeysPart0 :
    case5RowsForBlock106Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock106KeysPart0Item0 (case5BoolAndTrue case5SourceBlock106KeysPart0Item1 (case5BoolAndTrue case5SourceBlock106KeysPart0Item2 (case5BoolAndTrue case5SourceBlock106KeysPart0Item3 rfl))))

theorem case5SourceBlock106RowsPart1Item0 : case5RowOk ((106,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock106KeysPart1Item0 : decide (((106,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock106RowsPart1Item1 : case5RowOk ((106,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock106KeysPart1Item1 : decide (((106,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock106RowsPart1Item2 : case5RowOk ((106,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock106KeysPart1Item2 : decide (((106,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock106RowsPart1Item3 : case5RowOk ((106,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock106KeysPart1Item3 : decide (((106,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock106RowsPart1 : case5RowsForBlock106Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock106Part1, List.all_cons, List.all_nil, case5SourceBlock106RowsPart1Item0, case5SourceBlock106RowsPart1Item1, case5SourceBlock106RowsPart1Item2, case5SourceBlock106RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock106KeysPart1 :
    case5RowsForBlock106Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock106KeysPart1Item0 (case5BoolAndTrue case5SourceBlock106KeysPart1Item1 (case5BoolAndTrue case5SourceBlock106KeysPart1Item2 (case5BoolAndTrue case5SourceBlock106KeysPart1Item3 rfl))))

private theorem case5SourceBlock106RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry196.2) && ((sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 106) case5BEntry265.2))) = true := by decide +kernel

theorem case5SourceBlock106RowsPart2Item0 : case5RowOk ((106,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock106RowsPart2Item0_batch).1)
theorem case5SourceBlock106KeysPart2Item0 : decide (((106,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock106RowsPart2Item1 : case5RowOk ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart2Item0_batch).2).1)
theorem case5SourceBlock106KeysPart2Item1 : decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock106RowsPart2Item2 : case5RowOk ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock106RowsPart2Item0_batch).2).2)
theorem case5SourceBlock106KeysPart2Item2 : decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((106,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock106RowsPart2 : case5RowsForBlock106Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock106Part2, List.all_cons, List.all_nil, case5SourceBlock106RowsPart2Item0, case5SourceBlock106RowsPart2Item1, case5SourceBlock106RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock106KeysPart2 :
    case5RowsForBlock106Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((106,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((106,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock106KeysPart2Item0 (case5BoolAndTrue case5SourceBlock106KeysPart2Item1 (case5BoolAndTrue case5SourceBlock106KeysPart2Item2 rfl)))

theorem case5SourceBlock106Rows :
    case5RangeCheck case5ActualBlockRowsOK 106 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock106.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock106RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock106RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock106RowsPart0 p hp

theorem case5SourceBlock106Keys :
    case5RangeCheck case5ActualBlockKeysOK 106 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock106.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock106 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock106KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock106KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock106KeysPart0 p hp


theorem case5SourceBlock107Enum :
    case5RangeCheck case5RowBlockCheck 107 1 = true :=
  case5BoundedRows_check 107 (by decide +kernel)

private theorem case5SourceBlock107RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry187.2))) && (((sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 107) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock107RowsPart0Item0 : case5RowOk ((107,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock107KeysPart0Item0 : decide (((107,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock107RowsPart0Item1 : case5RowOk ((107,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock107KeysPart0Item1 : decide (((107,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock107RowsPart0Item2 : case5RowOk ((107,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock107KeysPart0Item2 : decide (((107,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock107RowsPart0Item3 : case5RowOk ((107,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock107KeysPart0Item3 : decide (((107,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock107RowsPart0 : case5RowsForBlock107Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock107Part0, List.all_cons, List.all_nil, case5SourceBlock107RowsPart0Item0, case5SourceBlock107RowsPart0Item1, case5SourceBlock107RowsPart0Item2, case5SourceBlock107RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock107KeysPart0 :
    case5RowsForBlock107Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock107KeysPart0Item0 (case5BoolAndTrue case5SourceBlock107KeysPart0Item1 (case5BoolAndTrue case5SourceBlock107KeysPart0Item2 (case5BoolAndTrue case5SourceBlock107KeysPart0Item3 rfl))))

theorem case5SourceBlock107RowsPart1Item0 : case5RowOk ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock107KeysPart1Item0 : decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock107RowsPart1Item1 : case5RowOk ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock107KeysPart1Item1 : decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock107RowsPart1Item2 : case5RowOk ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock107KeysPart1Item2 : decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock107RowsPart1Item3 : case5RowOk ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock107RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock107KeysPart1Item3 : decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((107,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock107RowsPart1 : case5RowsForBlock107Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock107Part1, List.all_cons, List.all_nil, case5SourceBlock107RowsPart1Item0, case5SourceBlock107RowsPart1Item1, case5SourceBlock107RowsPart1Item2, case5SourceBlock107RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock107KeysPart1 :
    case5RowsForBlock107Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((107,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((107,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock107KeysPart1Item0 (case5BoolAndTrue case5SourceBlock107KeysPart1Item1 (case5BoolAndTrue case5SourceBlock107KeysPart1Item2 (case5BoolAndTrue case5SourceBlock107KeysPart1Item3 rfl))))

theorem case5SourceBlock107Rows :
    case5RangeCheck case5ActualBlockRowsOK 107 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock107.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock107RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock107RowsPart0 p hp

theorem case5SourceBlock107Keys :
    case5RangeCheck case5ActualBlockKeysOK 107 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock107.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock107 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock107KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock107KeysPart0 p hp


theorem case5SourceBlock108Enum :
    case5RangeCheck case5RowBlockCheck 108 1 = true :=
  case5BoundedRows_check 108 (by decide +kernel)

private theorem case5SourceBlock108RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry176.2) && ((sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry265.2))) && (((sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 108) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock108RowsPart0Item0 : case5RowOk ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).1).1)
theorem case5SourceBlock108KeysPart0Item0 : decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock108RowsPart0Item1 : case5RowOk ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock108KeysPart0Item1 : decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock108RowsPart0Item2 : case5RowOk ((108,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock108KeysPart0Item2 : decide (((108,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock108RowsPart0Item3 : case5RowOk ((108,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock108KeysPart0Item3 : decide (((108,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock108RowsPart0 : case5RowsForBlock108Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock108Part0, List.all_cons, List.all_nil, case5SourceBlock108RowsPart0Item0, case5SourceBlock108RowsPart0Item1, case5SourceBlock108RowsPart0Item2, case5SourceBlock108RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock108KeysPart0 :
    case5RowsForBlock108Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock108KeysPart0Item0 (case5BoolAndTrue case5SourceBlock108KeysPart0Item1 (case5BoolAndTrue case5SourceBlock108KeysPart0Item2 (case5BoolAndTrue case5SourceBlock108KeysPart0Item3 rfl))))

theorem case5SourceBlock108RowsPart1Item0 : case5RowOk ((108,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock108KeysPart1Item0 : decide (((108,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock108RowsPart1Item1 : case5RowOk ((108,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock108KeysPart1Item1 : decide (((108,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock108RowsPart1Item2 : case5RowOk ((108,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((108,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock108RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock108KeysPart1Item2 : decide (((108,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((108,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock108RowsPart1 : case5RowsForBlock108Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock108Part1, List.all_cons, List.all_nil, case5SourceBlock108RowsPart1Item0, case5SourceBlock108RowsPart1Item1, case5SourceBlock108RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock108KeysPart1 :
    case5RowsForBlock108Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((108,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((108,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock108KeysPart1Item0 (case5BoolAndTrue case5SourceBlock108KeysPart1Item1 (case5BoolAndTrue case5SourceBlock108KeysPart1Item2 rfl)))

theorem case5SourceBlock108Rows :
    case5RangeCheck case5ActualBlockRowsOK 108 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock108.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock108RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock108RowsPart0 p hp

theorem case5SourceBlock108Keys :
    case5RangeCheck case5ActualBlockKeysOK 108 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock108.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock108 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock108KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock108KeysPart0 p hp


theorem case5SourceBlock109Enum :
    case5RangeCheck case5RowBlockCheck 109 1 = true :=
  case5BoundedRows_check 109 (by decide +kernel)

private theorem case5SourceBlock109RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock109RowsPart0Item0 : case5RowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock109KeysPart0Item0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock109RowsPart0Item1 : case5RowOk ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock109KeysPart0Item1 : decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock109RowsPart0Item2 : case5RowOk ((109,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock109KeysPart0Item2 : decide (((109,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock109RowsPart0Item3 : case5RowOk ((109,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock109KeysPart0Item3 : decide (((109,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock109RowsPart0 : case5RowsForBlock109Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock109Part0, List.all_cons, List.all_nil, case5SourceBlock109RowsPart0Item0, case5SourceBlock109RowsPart0Item1, case5SourceBlock109RowsPart0Item2, case5SourceBlock109RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock109KeysPart0 :
    case5RowsForBlock109Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock109KeysPart0Item0 (case5BoolAndTrue case5SourceBlock109KeysPart0Item1 (case5BoolAndTrue case5SourceBlock109KeysPart0Item2 (case5BoolAndTrue case5SourceBlock109KeysPart0Item3 rfl))))

theorem case5SourceBlock109RowsPart1Item0 : case5RowOk ((109,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock109KeysPart1Item0 : decide (((109,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock109RowsPart1Item1 : case5RowOk ((109,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock109KeysPart1Item1 : decide (((109,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock109RowsPart1Item2 : case5RowOk ((109,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock109KeysPart1Item2 : decide (((109,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock109RowsPart1Item3 : case5RowOk ((109,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock109RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock109KeysPart1Item3 : decide (((109,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock109RowsPart1 : case5RowsForBlock109Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock109Part1, List.all_cons, List.all_nil, case5SourceBlock109RowsPart1Item0, case5SourceBlock109RowsPart1Item1, case5SourceBlock109RowsPart1Item2, case5SourceBlock109RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock109KeysPart1 :
    case5RowsForBlock109Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((109,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock109KeysPart1Item0 (case5BoolAndTrue case5SourceBlock109KeysPart1Item1 (case5BoolAndTrue case5SourceBlock109KeysPart1Item2 (case5BoolAndTrue case5SourceBlock109KeysPart1Item3 rfl))))

private theorem case5SourceBlock109RowsPart2Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 109) case5BEntry272.2) = true := by decide +kernel

theorem case5SourceBlock109RowsPart2Item0 : case5RowOk ((109,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((109,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero case5SourceBlock109RowsPart2Item0_batch)
theorem case5SourceBlock109KeysPart2Item0 : decide (((109,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((109,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock109RowsPart2 : case5RowsForBlock109Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock109Part2, List.all_cons, List.all_nil, case5SourceBlock109RowsPart2Item0, Bool.true_and]

theorem case5SourceBlock109KeysPart2 :
    case5RowsForBlock109Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((109,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock109KeysPart2Item0 rfl)

theorem case5SourceBlock109Rows :
    case5RangeCheck case5ActualBlockRowsOK 109 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock109.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock109RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock109RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock109RowsPart0 p hp

theorem case5SourceBlock109Keys :
    case5RangeCheck case5ActualBlockKeysOK 109 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock109.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock109 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock109KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock109KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock109KeysPart0 p hp


theorem case5SourceBlock110Enum :
    case5RangeCheck case5RowBlockCheck 110 1 = true :=
  case5BoundedRows_check 110 (by decide +kernel)

private theorem case5SourceBlock110RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock110RowsPart0Item0 : case5RowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock110KeysPart0Item0 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock110RowsPart0Item1 : case5RowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock110KeysPart0Item1 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock110RowsPart0Item2 : case5RowOk ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock110KeysPart0Item2 : decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock110RowsPart0Item3 : case5RowOk ((110,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock110KeysPart0Item3 : decide (((110,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock110RowsPart0 : case5RowsForBlock110Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock110Part0, List.all_cons, List.all_nil, case5SourceBlock110RowsPart0Item0, case5SourceBlock110RowsPart0Item1, case5SourceBlock110RowsPart0Item2, case5SourceBlock110RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock110KeysPart0 :
    case5RowsForBlock110Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock110KeysPart0Item0 (case5BoolAndTrue case5SourceBlock110KeysPart0Item1 (case5BoolAndTrue case5SourceBlock110KeysPart0Item2 (case5BoolAndTrue case5SourceBlock110KeysPart0Item3 rfl))))

theorem case5SourceBlock110RowsPart1Item0 : case5RowOk ((110,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock110KeysPart1Item0 : decide (((110,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock110RowsPart1Item1 : case5RowOk ((110,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock110KeysPart1Item1 : decide (((110,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock110RowsPart1Item2 : case5RowOk ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock110KeysPart1Item2 : decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock110RowsPart1Item3 : case5RowOk ((110,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock110KeysPart1Item3 : decide (((110,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock110RowsPart1 : case5RowsForBlock110Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock110Part1, List.all_cons, List.all_nil, case5SourceBlock110RowsPart1Item0, case5SourceBlock110RowsPart1Item1, case5SourceBlock110RowsPart1Item2, case5SourceBlock110RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock110KeysPart1 :
    case5RowsForBlock110Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock110KeysPart1Item0 (case5BoolAndTrue case5SourceBlock110KeysPart1Item1 (case5BoolAndTrue case5SourceBlock110KeysPart1Item2 (case5BoolAndTrue case5SourceBlock110KeysPart1Item3 rfl))))

private theorem case5SourceBlock110RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry271.2) && ((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry272.2))) && ((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry276.2) && ((sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 110) case5BEntry289.2)))) = true := by decide +kernel

theorem case5SourceBlock110RowsPart2Item0 : case5RowOk ((110,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).1).1)
theorem case5SourceBlock110KeysPart2Item0 : decide (((110,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock110RowsPart2Item1 : case5RowOk ((110,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock110KeysPart2Item1 : decide (((110,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock110RowsPart2Item2 : case5RowOk ((110,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock110KeysPart2Item2 : decide (((110,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock110RowsPart2Item3 : case5RowOk ((110,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).2).1)
theorem case5SourceBlock110KeysPart2Item3 : decide (((110,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock110RowsPart2 : case5RowsForBlock110Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock110Part2, List.all_cons, List.all_nil, case5SourceBlock110RowsPart2Item0, case5SourceBlock110RowsPart2Item1, case5SourceBlock110RowsPart2Item2, case5SourceBlock110RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock110KeysPart2 :
    case5RowsForBlock110Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock110KeysPart2Item0 (case5BoolAndTrue case5SourceBlock110KeysPart2Item1 (case5BoolAndTrue case5SourceBlock110KeysPart2Item2 (case5BoolAndTrue case5SourceBlock110KeysPart2Item3 rfl))))

theorem case5SourceBlock110RowsPart3Item0 : case5RowOk ((110,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock110KeysPart3Item0 : decide (((110,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock110RowsPart3Item1 : case5RowOk ((110,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((110,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock110RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock110KeysPart3Item1 : decide (((110,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((110,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock110RowsPart3 : case5RowsForBlock110Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock110Part3, List.all_cons, List.all_nil, case5SourceBlock110RowsPart3Item0, case5SourceBlock110RowsPart3Item1, Bool.true_and]

theorem case5SourceBlock110KeysPart3 :
    case5RowsForBlock110Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((110,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((110,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock110KeysPart3Item0 (case5BoolAndTrue case5SourceBlock110KeysPart3Item1 rfl))

theorem case5SourceBlock110Rows :
    case5RangeCheck case5ActualBlockRowsOK 110 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock110.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock110RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock110RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock110RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock110RowsPart0 p hp

theorem case5SourceBlock110Keys :
    case5RangeCheck case5ActualBlockKeysOK 110 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock110.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock110 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock110KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock110KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock110KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock110KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
