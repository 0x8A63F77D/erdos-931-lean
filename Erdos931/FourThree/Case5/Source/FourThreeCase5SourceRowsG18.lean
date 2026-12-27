module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock83Enum :
    case5RangeCheck case5RowBlockCheck 83 1 = true :=
  case5BoundedRows_check 83 (by decide +kernel)

private theorem case5SourceBlock83RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart0Item0 : case5RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart0Item0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock83RowsPart0Item1 : case5RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart0Item1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock83RowsPart0Item2 : case5RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart0Item2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock83RowsPart0Item3 : case5RowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart0Item3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock83RowsPart0 : case5RowsForBlock83Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part0, List.all_cons, List.all_nil, case5SourceBlock83RowsPart0Item0, case5SourceBlock83RowsPart0Item1, case5SourceBlock83RowsPart0Item2, case5SourceBlock83RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart0 :
    case5RowsForBlock83Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart0Item0 (case5BoolAndTrue case5SourceBlock83KeysPart0Item1 (case5BoolAndTrue case5SourceBlock83KeysPart0Item2 (case5BoolAndTrue case5SourceBlock83KeysPart0Item3 rfl))))

theorem case5SourceBlock83RowsPart1Item0 : case5RowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart1Item0 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock83RowsPart1Item1 : case5RowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart1Item1 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock83RowsPart1Item2 : case5RowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart1Item2 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock83RowsPart1Item3 : case5RowOk ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart1Item3 : decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock83RowsPart1 : case5RowsForBlock83Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part1, List.all_cons, List.all_nil, case5SourceBlock83RowsPart1Item0, case5SourceBlock83RowsPart1Item1, case5SourceBlock83RowsPart1Item2, case5SourceBlock83RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart1 :
    case5RowsForBlock83Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart1Item0 (case5BoolAndTrue case5SourceBlock83KeysPart1Item1 (case5BoolAndTrue case5SourceBlock83KeysPart1Item2 (case5BoolAndTrue case5SourceBlock83KeysPart1Item3 rfl))))

private theorem case5SourceBlock83RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry292.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry305.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry322.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry269.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry279.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart2Item0 : case5RowOk ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart2Item0 : decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock83RowsPart2Item1 : case5RowOk ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart2Item1 : decide (((83,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305 (by decide))

theorem case5SourceBlock83RowsPart2Item2 : case5RowOk ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry322 case5BEntryMem322
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart2Item2 : decide (((83,⟨3,1,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,10,0⟩) : ℕ × Case5RowKey) case5BEntry322 case5BEntryMem322 (by decide))

theorem case5SourceBlock83RowsPart2Item3 : case5RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart2Item3 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock83RowsPart2 : case5RowsForBlock83Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part2, List.all_cons, List.all_nil, case5SourceBlock83RowsPart2Item0, case5SourceBlock83RowsPart2Item1, case5SourceBlock83RowsPart2Item2, case5SourceBlock83RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart2 :
    case5RowsForBlock83Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,10,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart2Item0 (case5BoolAndTrue case5SourceBlock83KeysPart2Item1 (case5BoolAndTrue case5SourceBlock83KeysPart2Item2 (case5BoolAndTrue case5SourceBlock83KeysPart2Item3 rfl))))

theorem case5SourceBlock83RowsPart3Item0 : case5RowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart3Item0 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock83RowsPart3Item1 : case5RowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart3Item1 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock83RowsPart3Item2 : case5RowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart3Item2 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock83RowsPart3Item3 : case5RowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart3Item3 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock83RowsPart3 : case5RowsForBlock83Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part3, List.all_cons, List.all_nil, case5SourceBlock83RowsPart3Item0, case5SourceBlock83RowsPart3Item1, case5SourceBlock83RowsPart3Item2, case5SourceBlock83RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart3 :
    case5RowsForBlock83Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart3Item0 (case5BoolAndTrue case5SourceBlock83KeysPart3Item1 (case5BoolAndTrue case5SourceBlock83KeysPart3Item2 (case5BoolAndTrue case5SourceBlock83KeysPart3Item3 rfl))))

private theorem case5SourceBlock83RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry285.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry293.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry306.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry323.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry286.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart4Item0 : case5RowOk ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart4Item0 : decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock83RowsPart4Item1 : case5RowOk ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart4Item1 : decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock83RowsPart4Item2 : case5RowOk ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart4Item2 : decide (((83,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306 (by decide))

theorem case5SourceBlock83RowsPart4Item3 : case5RowOk ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry323 case5BEntryMem323
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart4Item3 : decide (((83,⟨3,1,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,8,1⟩) : ℕ × Case5RowKey) case5BEntry323 case5BEntryMem323 (by decide))

theorem case5SourceBlock83RowsPart4 : case5RowsForBlock83Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part4, List.all_cons, List.all_nil, case5SourceBlock83RowsPart4Item0, case5SourceBlock83RowsPart4Item1, case5SourceBlock83RowsPart4Item2, case5SourceBlock83RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart4 :
    case5RowsForBlock83Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,8,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart4Item0 (case5BoolAndTrue case5SourceBlock83KeysPart4Item1 (case5BoolAndTrue case5SourceBlock83KeysPart4Item2 (case5BoolAndTrue case5SourceBlock83KeysPart4Item3 rfl))))

theorem case5SourceBlock83RowsPart5Item0 : case5RowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart5Item0 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock83RowsPart5Item1 : case5RowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart5Item1 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock83RowsPart5Item2 : case5RowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart5Item2 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock83RowsPart5Item3 : case5RowOk ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart5Item3 : decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock83RowsPart5 : case5RowsForBlock83Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part5, List.all_cons, List.all_nil, case5SourceBlock83RowsPart5Item0, case5SourceBlock83RowsPart5Item1, case5SourceBlock83RowsPart5Item2, case5SourceBlock83RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart5 :
    case5RowsForBlock83Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart5Item0 (case5BoolAndTrue case5SourceBlock83KeysPart5Item1 (case5BoolAndTrue case5SourceBlock83KeysPart5Item2 (case5BoolAndTrue case5SourceBlock83KeysPart5Item3 rfl))))

private theorem case5SourceBlock83RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry294.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry307.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry324.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry281.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry287.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry295.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry308.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry325.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart6Item0 : case5RowOk ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart6Item0 : decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock83RowsPart6Item1 : case5RowOk ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart6Item1 : decide (((83,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307 (by decide))

theorem case5SourceBlock83RowsPart6Item2 : case5RowOk ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry324 case5BEntryMem324
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart6Item2 : decide (((83,⟨3,1,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,6,2⟩) : ℕ × Case5RowKey) case5BEntry324 case5BEntryMem324 (by decide))

theorem case5SourceBlock83RowsPart6Item3 : case5RowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart6Item3 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock83RowsPart6 : case5RowsForBlock83Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part6, List.all_cons, List.all_nil, case5SourceBlock83RowsPart6Item0, case5SourceBlock83RowsPart6Item1, case5SourceBlock83RowsPart6Item2, case5SourceBlock83RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart6 :
    case5RowsForBlock83Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,6,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart6Item0 (case5BoolAndTrue case5SourceBlock83KeysPart6Item1 (case5BoolAndTrue case5SourceBlock83KeysPart6Item2 (case5BoolAndTrue case5SourceBlock83KeysPart6Item3 rfl))))

theorem case5SourceBlock83RowsPart7Item0 : case5RowOk ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart7Item0 : decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock83RowsPart7Item1 : case5RowOk ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart7Item1 : decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock83RowsPart7Item2 : case5RowOk ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart7Item2 : decide (((83,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308 (by decide))

theorem case5SourceBlock83RowsPart7Item3 : case5RowOk ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry325 case5BEntryMem325
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart7Item3 : decide (((83,⟨3,1,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,4,3⟩) : ℕ × Case5RowKey) case5BEntry325 case5BEntryMem325 (by decide))

theorem case5SourceBlock83RowsPart7 : case5RowsForBlock83Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part7, List.all_cons, List.all_nil, case5SourceBlock83RowsPart7Item0, case5SourceBlock83RowsPart7Item1, case5SourceBlock83RowsPart7Item2, case5SourceBlock83RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart7 :
    case5RowsForBlock83Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,4,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart7Item0 (case5BoolAndTrue case5SourceBlock83KeysPart7Item1 (case5BoolAndTrue case5SourceBlock83KeysPart7Item2 (case5BoolAndTrue case5SourceBlock83KeysPart7Item3 rfl))))

private theorem case5SourceBlock83RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry296.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry309.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry326.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry327.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry289.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry298.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart8Item0 : case5RowOk ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart8Item0 : decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock83RowsPart8Item1 : case5RowOk ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart8Item1 : decide (((83,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309 (by decide))

theorem case5SourceBlock83RowsPart8Item2 : case5RowOk ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry326 case5BEntryMem326
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart8Item2 : decide (((83,⟨3,1,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,2,4⟩) : ℕ × Case5RowKey) case5BEntry326 case5BEntryMem326 (by decide))

theorem case5SourceBlock83RowsPart8Item3 : case5RowOk ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry327 case5BEntryMem327
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart8Item3 : decide (((83,⟨3,1,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,1,0,5⟩) : ℕ × Case5RowKey) case5BEntry327 case5BEntryMem327 (by decide))

theorem case5SourceBlock83RowsPart8 : case5RowsForBlock83Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part8, List.all_cons, List.all_nil, case5SourceBlock83RowsPart8Item0, case5SourceBlock83RowsPart8Item1, case5SourceBlock83RowsPart8Item2, case5SourceBlock83RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart8 :
    case5RowsForBlock83Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,2,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,1,0,5⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart8Item0 (case5BoolAndTrue case5SourceBlock83KeysPart8Item1 (case5BoolAndTrue case5SourceBlock83KeysPart8Item2 (case5BoolAndTrue case5SourceBlock83KeysPart8Item3 rfl))))

theorem case5SourceBlock83RowsPart9Item0 : case5RowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart9Item0 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock83RowsPart9Item1 : case5RowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart9Item1 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock83RowsPart9Item2 : case5RowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart9Item2 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock83RowsPart9Item3 : case5RowOk ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart9Item3 : decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock83RowsPart9 : case5RowsForBlock83Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part9, List.all_cons, List.all_nil, case5SourceBlock83RowsPart9Item0, case5SourceBlock83RowsPart9Item1, case5SourceBlock83RowsPart9Item2, case5SourceBlock83RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart9 :
    case5RowsForBlock83Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart9Item0 (case5BoolAndTrue case5SourceBlock83KeysPart9Item1 (case5BoolAndTrue case5SourceBlock83KeysPart9Item2 (case5BoolAndTrue case5SourceBlock83KeysPart9Item3 rfl))))

private theorem case5SourceBlock83RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry310.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry311.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry328.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry329.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry299.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry300.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry312.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry313.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart10Item0 : case5RowOk ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart10Item0 : decide (((83,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock83RowsPart10Item1 : case5RowOk ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart10Item1 : decide (((83,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311 (by decide))

theorem case5SourceBlock83RowsPart10Item2 : case5RowOk ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry328 case5BEntryMem328
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart10Item2 : decide (((83,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry328 case5BEntryMem328 (by decide))

theorem case5SourceBlock83RowsPart10Item3 : case5RowOk ((83,⟨3,1,1,2,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry329 case5BEntryMem329
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart10Item3 : decide (((83,⟨3,1,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,7,0⟩) : ℕ × Case5RowKey) case5BEntry329 case5BEntryMem329 (by decide))

theorem case5SourceBlock83RowsPart10 : case5RowsForBlock83Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part10, List.all_cons, List.all_nil, case5SourceBlock83RowsPart10Item0, case5SourceBlock83RowsPart10Item1, case5SourceBlock83RowsPart10Item2, case5SourceBlock83RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart10 :
    case5RowsForBlock83Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart10Item0 (case5BoolAndTrue case5SourceBlock83KeysPart10Item1 (case5BoolAndTrue case5SourceBlock83KeysPart10Item2 (case5BoolAndTrue case5SourceBlock83KeysPart10Item3 rfl))))

theorem case5SourceBlock83RowsPart11Item0 : case5RowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart11Item0 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock83RowsPart11Item1 : case5RowOk ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart11Item1 : decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock83RowsPart11Item2 : case5RowOk ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart11Item2 : decide (((83,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock83RowsPart11Item3 : case5RowOk ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart11Item3 : decide (((83,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313 (by decide))

theorem case5SourceBlock83RowsPart11 : case5RowsForBlock83Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part11, List.all_cons, List.all_nil, case5SourceBlock83RowsPart11Item0, case5SourceBlock83RowsPart11Item1, case5SourceBlock83RowsPart11Item2, case5SourceBlock83RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart11 :
    case5RowsForBlock83Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart11Item0 (case5BoolAndTrue case5SourceBlock83KeysPart11Item1 (case5BoolAndTrue case5SourceBlock83KeysPart11Item2 (case5BoolAndTrue case5SourceBlock83KeysPart11Item3 rfl))))

private theorem case5SourceBlock83RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry330.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry331.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry314.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry315.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry332.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry333.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry334.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry335.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart12Item0 : case5RowOk ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry330 case5BEntryMem330
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart12Item0 : decide (((83,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry330 case5BEntryMem330 (by decide))

theorem case5SourceBlock83RowsPart12Item1 : case5RowOk ((83,⟨3,1,1,2,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry331 case5BEntryMem331
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart12Item1 : decide (((83,⟨3,1,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,5,1⟩) : ℕ × Case5RowKey) case5BEntry331 case5BEntryMem331 (by decide))

theorem case5SourceBlock83RowsPart12Item2 : case5RowOk ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart12Item2 : decide (((83,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock83RowsPart12Item3 : case5RowOk ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart12Item3 : decide (((83,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315 (by decide))

theorem case5SourceBlock83RowsPart12 : case5RowsForBlock83Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part12, List.all_cons, List.all_nil, case5SourceBlock83RowsPart12Item0, case5SourceBlock83RowsPart12Item1, case5SourceBlock83RowsPart12Item2, case5SourceBlock83RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart12 :
    case5RowsForBlock83Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart12Item0 (case5BoolAndTrue case5SourceBlock83KeysPart12Item1 (case5BoolAndTrue case5SourceBlock83KeysPart12Item2 (case5BoolAndTrue case5SourceBlock83KeysPart12Item3 rfl))))

theorem case5SourceBlock83RowsPart13Item0 : case5RowOk ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry332 case5BEntryMem332
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart13Item0 : decide (((83,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry332 case5BEntryMem332 (by decide))

theorem case5SourceBlock83RowsPart13Item1 : case5RowOk ((83,⟨3,1,1,2,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry333 case5BEntryMem333
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart13Item1 : decide (((83,⟨3,1,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,3,2⟩) : ℕ × Case5RowKey) case5BEntry333 case5BEntryMem333 (by decide))

theorem case5SourceBlock83RowsPart13Item2 : case5RowOk ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry334 case5BEntryMem334
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart13Item2 : decide (((83,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry334 case5BEntryMem334 (by decide))

theorem case5SourceBlock83RowsPart13Item3 : case5RowOk ((83,⟨3,1,1,2,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry335 case5BEntryMem335
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart13Item3 : decide (((83,⟨3,1,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,2,1,3⟩) : ℕ × Case5RowKey) case5BEntry335 case5BEntryMem335 (by decide))

theorem case5SourceBlock83RowsPart13 : case5RowsForBlock83Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part13, List.all_cons, List.all_nil, case5SourceBlock83RowsPart13Item0, case5SourceBlock83RowsPart13Item1, case5SourceBlock83RowsPart13Item2, case5SourceBlock83RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart13 :
    case5RowsForBlock83Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,2,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart13Item0 (case5BoolAndTrue case5SourceBlock83KeysPart13Item1 (case5BoolAndTrue case5SourceBlock83KeysPart13Item2 (case5BoolAndTrue case5SourceBlock83KeysPart13Item3 rfl))))

private theorem case5SourceBlock83RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry316.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry317.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry336.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry337.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry338.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry339.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry340.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry341.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart14Item0 : case5RowOk ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart14Item0 : decide (((83,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock83RowsPart14Item1 : case5RowOk ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart14Item1 : decide (((83,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317 (by decide))

theorem case5SourceBlock83RowsPart14Item2 : case5RowOk ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart14Item2 : decide (((83,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336 (by decide))

theorem case5SourceBlock83RowsPart14Item3 : case5RowOk ((83,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry337 case5BEntryMem337
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart14Item3 : decide (((83,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry337 case5BEntryMem337 (by decide))

theorem case5SourceBlock83RowsPart14 : case5RowsForBlock83Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part14, List.all_cons, List.all_nil, case5SourceBlock83RowsPart14Item0, case5SourceBlock83RowsPart14Item1, case5SourceBlock83RowsPart14Item2, case5SourceBlock83RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart14 :
    case5RowsForBlock83Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart14Item0 (case5BoolAndTrue case5SourceBlock83KeysPart14Item1 (case5BoolAndTrue case5SourceBlock83KeysPart14Item2 (case5BoolAndTrue case5SourceBlock83KeysPart14Item3 rfl))))

theorem case5SourceBlock83RowsPart15Item0 : case5RowOk ((83,⟨3,1,1,3,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry338 case5BEntryMem338
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart15Item0 : decide (((83,⟨3,1,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,4,0⟩) : ℕ × Case5RowKey) case5BEntry338 case5BEntryMem338 (by decide))

theorem case5SourceBlock83RowsPart15Item1 : case5RowOk ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart15Item1 : decide (((83,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339 (by decide))

theorem case5SourceBlock83RowsPart15Item2 : case5RowOk ((83,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry340 case5BEntryMem340
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart15Item2 : decide (((83,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry340 case5BEntryMem340 (by decide))

theorem case5SourceBlock83RowsPart15Item3 : case5RowOk ((83,⟨3,1,1,3,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry341 case5BEntryMem341
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart15Item3 : decide (((83,⟨3,1,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,2,1⟩) : ℕ × Case5RowKey) case5BEntry341 case5BEntryMem341 (by decide))

theorem case5SourceBlock83RowsPart15 : case5RowsForBlock83Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part15, List.all_cons, List.all_nil, case5SourceBlock83RowsPart15Item0, case5SourceBlock83RowsPart15Item1, case5SourceBlock83RowsPart15Item2, case5SourceBlock83RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart15 :
    case5RowsForBlock83Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,3,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,3,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart15Item0 (case5BoolAndTrue case5SourceBlock83KeysPart15Item1 (case5BoolAndTrue case5SourceBlock83KeysPart15Item2 (case5BoolAndTrue case5SourceBlock83KeysPart15Item3 rfl))))

private theorem case5SourceBlock83RowsPart16Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry342.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry343.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry344.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry273.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry282.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry290.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry301.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart16Item0 : case5RowOk ((83,⟨3,1,1,3,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry342 case5BEntryMem342
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart16Item0 : decide (((83,⟨3,1,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,3,0,2⟩) : ℕ × Case5RowKey) case5BEntry342 case5BEntryMem342 (by decide))

theorem case5SourceBlock83RowsPart16Item1 : case5RowOk ((83,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry343 case5BEntryMem343
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart16Item1 : decide (((83,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry343 case5BEntryMem343 (by decide))

theorem case5SourceBlock83RowsPart16Item2 : case5RowOk ((83,⟨3,1,1,4,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry344 case5BEntryMem344
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart16Item2 : decide (((83,⟨3,1,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,1,4,1,0⟩) : ℕ × Case5RowKey) case5BEntry344 case5BEntryMem344 (by decide))

theorem case5SourceBlock83RowsPart16Item3 : case5RowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart16Item3 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock83RowsPart16 : case5RowsForBlock83Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part16, List.all_cons, List.all_nil, case5SourceBlock83RowsPart16Item0, case5SourceBlock83RowsPart16Item1, case5SourceBlock83RowsPart16Item2, case5SourceBlock83RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart16 :
    case5RowsForBlock83Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,1,3,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,1,4,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart16Item0 (case5BoolAndTrue case5SourceBlock83KeysPart16Item1 (case5BoolAndTrue case5SourceBlock83KeysPart16Item2 (case5BoolAndTrue case5SourceBlock83KeysPart16Item3 rfl))))

theorem case5SourceBlock83RowsPart17Item0 : case5RowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart17Item0 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock83RowsPart17Item1 : case5RowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart17Item1 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock83RowsPart17Item2 : case5RowOk ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart17Item2 : decide (((83,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock83RowsPart17Item3 : case5RowOk ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart16Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart17Item3 : decide (((83,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301 (by decide))

theorem case5SourceBlock83RowsPart17 : case5RowsForBlock83Part17.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part17, List.all_cons, List.all_nil, case5SourceBlock83RowsPart17Item0, case5SourceBlock83RowsPart17Item1, case5SourceBlock83RowsPart17Item2, case5SourceBlock83RowsPart17Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart17 :
    case5RowsForBlock83Part17.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart17Item0 (case5BoolAndTrue case5SourceBlock83KeysPart17Item1 (case5BoolAndTrue case5SourceBlock83KeysPart17Item2 (case5BoolAndTrue case5SourceBlock83KeysPart17Item3 rfl))))

private theorem case5SourceBlock83RowsPart18Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry318.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry345.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry283.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry291.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry302.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry319.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry346.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry303.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart18Item0 : case5RowOk ((83,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry318 case5BEntryMem318
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart18Item0 : decide (((83,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry318 case5BEntryMem318 (by decide))

theorem case5SourceBlock83RowsPart18Item1 : case5RowOk ((83,⟨3,1,2,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry345 case5BEntryMem345
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart18Item1 : decide (((83,⟨3,1,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry345 case5BEntryMem345 (by decide))

theorem case5SourceBlock83RowsPart18Item2 : case5RowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart18Item2 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock83RowsPart18Item3 : case5RowOk ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart18Item3 : decide (((83,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock83RowsPart18 : case5RowsForBlock83Part18.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part18, List.all_cons, List.all_nil, case5SourceBlock83RowsPart18Item0, case5SourceBlock83RowsPart18Item1, case5SourceBlock83RowsPart18Item2, case5SourceBlock83RowsPart18Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart18 :
    case5RowsForBlock83Part18.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart18Item0 (case5BoolAndTrue case5SourceBlock83KeysPart18Item1 (case5BoolAndTrue case5SourceBlock83KeysPart18Item2 (case5BoolAndTrue case5SourceBlock83KeysPart18Item3 rfl))))

theorem case5SourceBlock83RowsPart19Item0 : case5RowOk ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart19Item0 : decide (((83,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302 (by decide))

theorem case5SourceBlock83RowsPart19Item1 : case5RowOk ((83,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry319 case5BEntryMem319
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart19Item1 : decide (((83,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry319 case5BEntryMem319 (by decide))

theorem case5SourceBlock83RowsPart19Item2 : case5RowOk ((83,⟨3,1,2,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry346 case5BEntryMem346
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart19Item2 : decide (((83,⟨3,1,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry346 case5BEntryMem346 (by decide))

theorem case5SourceBlock83RowsPart19Item3 : case5RowOk ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart18Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart19Item3 : decide (((83,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303 (by decide))

theorem case5SourceBlock83RowsPart19 : case5RowsForBlock83Part19.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part19, List.all_cons, List.all_nil, case5SourceBlock83RowsPart19Item0, case5SourceBlock83RowsPart19Item1, case5SourceBlock83RowsPart19Item2, case5SourceBlock83RowsPart19Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart19 :
    case5RowsForBlock83Part19.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart19Item0 (case5BoolAndTrue case5SourceBlock83KeysPart19Item1 (case5BoolAndTrue case5SourceBlock83KeysPart19Item2 (case5BoolAndTrue case5SourceBlock83KeysPart19Item3 rfl))))

private theorem case5SourceBlock83RowsPart20Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry320.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry347.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry348.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry349.2))) && (((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry304.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry321.2)) && ((sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry350.2) && (sparseRow (case5LookupBlock case5BlockCache 83) case5BEntry351.2)))) = true := by decide +kernel

theorem case5SourceBlock83RowsPart20Item0 : case5RowOk ((83,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry320 case5BEntryMem320
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).1).1).1)
theorem case5SourceBlock83KeysPart20Item0 : decide (((83,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry320 case5BEntryMem320 (by decide))

theorem case5SourceBlock83RowsPart20Item1 : case5RowOk ((83,⟨3,1,2,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry347 case5BEntryMem347
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).1).1).2)
theorem case5SourceBlock83KeysPart20Item1 : decide (((83,⟨3,1,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry347 case5BEntryMem347 (by decide))

theorem case5SourceBlock83RowsPart20Item2 : case5RowOk ((83,⟨3,1,2,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry348 case5BEntryMem348
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).1).2).1)
theorem case5SourceBlock83KeysPart20Item2 : decide (((83,⟨3,1,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry348 case5BEntryMem348 (by decide))

theorem case5SourceBlock83RowsPart20Item3 : case5RowOk ((83,⟨3,1,2,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry349 case5BEntryMem349
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).1).2).2)
theorem case5SourceBlock83KeysPart20Item3 : decide (((83,⟨3,1,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,2,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry349 case5BEntryMem349 (by decide))

theorem case5SourceBlock83RowsPart20 : case5RowsForBlock83Part20.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part20, List.all_cons, List.all_nil, case5SourceBlock83RowsPart20Item0, case5SourceBlock83RowsPart20Item1, case5SourceBlock83RowsPart20Item2, case5SourceBlock83RowsPart20Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart20 :
    case5RowsForBlock83Part20.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,2,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart20Item0 (case5BoolAndTrue case5SourceBlock83KeysPart20Item1 (case5BoolAndTrue case5SourceBlock83KeysPart20Item2 (case5BoolAndTrue case5SourceBlock83KeysPart20Item3 rfl))))

theorem case5SourceBlock83RowsPart21Item0 : case5RowOk ((83,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).2).1).1)
theorem case5SourceBlock83KeysPart21Item0 : decide (((83,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304 (by decide))

theorem case5SourceBlock83RowsPart21Item1 : case5RowOk ((83,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry321 case5BEntryMem321
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).2).1).2)
theorem case5SourceBlock83KeysPart21Item1 : decide (((83,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry321 case5BEntryMem321 (by decide))

theorem case5SourceBlock83RowsPart21Item2 : case5RowOk ((83,⟨3,1,3,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry350 case5BEntryMem350
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).2).2).1)
theorem case5SourceBlock83KeysPart21Item2 : decide (((83,⟨3,1,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,3,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry350 case5BEntryMem350 (by decide))

theorem case5SourceBlock83RowsPart21Item3 : case5RowOk ((83,⟨3,1,3,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((83,⟨3,1,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry351 case5BEntryMem351
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock83RowsPart20Item0_batch).2).2).2)
theorem case5SourceBlock83KeysPart21Item3 : decide (((83,⟨3,1,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((83,⟨3,1,3,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry351 case5BEntryMem351 (by decide))

theorem case5SourceBlock83RowsPart21 : case5RowsForBlock83Part21.all case5RowOk = true := by
  simp only [case5RowsForBlock83Part21, List.all_cons, List.all_nil, case5SourceBlock83RowsPart21Item0, case5SourceBlock83RowsPart21Item1, case5SourceBlock83RowsPart21Item2, case5SourceBlock83RowsPart21Item3, Bool.true_and]

theorem case5SourceBlock83KeysPart21 :
    case5RowsForBlock83Part21.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((83,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,3,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((83,⟨3,1,3,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock83KeysPart21Item0 (case5BoolAndTrue case5SourceBlock83KeysPart21Item1 (case5BoolAndTrue case5SourceBlock83KeysPart21Item2 (case5BoolAndTrue case5SourceBlock83KeysPart21Item3 rfl))))

theorem case5SourceBlock83Rows :
    case5RangeCheck case5ActualBlockRowsOK 83 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock83.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock83 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock83RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock83RowsPart0 p hp

theorem case5SourceBlock83Keys :
    case5RangeCheck case5ActualBlockKeysOK 83 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock83.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock83 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart21 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart21 p hPart21
  rcases or_comm.mp (List.mem_append.mp hp) with hPart20 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart20 p hPart20
  rcases or_comm.mp (List.mem_append.mp hp) with hPart19 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart19 p hPart19
  rcases or_comm.mp (List.mem_append.mp hp) with hPart18 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart18 p hPart18
  rcases or_comm.mp (List.mem_append.mp hp) with hPart17 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart17 p hPart17
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock83KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock83KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
