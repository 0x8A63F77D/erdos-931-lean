module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock82Enum :
    case5RangeCheck case5RowBlockCheck 82 1 = true :=
  case5BoundedRows_check 82 (by decide +kernel)

private theorem case5SourceBlock82RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry266.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry268.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry274.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry278.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart0Item0 : case5RowOk ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart0Item0 : decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock82RowsPart0Item1 : case5RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart0Item1 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock82RowsPart0Item2 : case5RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart0Item2 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock82RowsPart0Item3 : case5RowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart0Item3 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock82RowsPart0 : case5RowsForBlock82Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part0, List.all_cons, List.all_nil, case5SourceBlock82RowsPart0Item0, case5SourceBlock82RowsPart0Item1, case5SourceBlock82RowsPart0Item2, case5SourceBlock82RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart0 :
    case5RowsForBlock82Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart0Item0 (case5BoolAndTrue case5SourceBlock82KeysPart0Item1 (case5BoolAndTrue case5SourceBlock82KeysPart0Item2 (case5BoolAndTrue case5SourceBlock82KeysPart0Item3 rfl))))

theorem case5SourceBlock82RowsPart1Item0 : case5RowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart1Item0 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock82RowsPart1Item1 : case5RowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart1Item1 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock82RowsPart1Item2 : case5RowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart1Item2 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock82RowsPart1Item3 : case5RowOk ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart1Item3 : decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock82RowsPart1 : case5RowsForBlock82Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part1, List.all_cons, List.all_nil, case5SourceBlock82RowsPart1Item0, case5SourceBlock82RowsPart1Item1, case5SourceBlock82RowsPart1Item2, case5SourceBlock82RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart1 :
    case5RowsForBlock82Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart1Item0 (case5BoolAndTrue case5SourceBlock82KeysPart1Item1 (case5BoolAndTrue case5SourceBlock82KeysPart1Item2 (case5BoolAndTrue case5SourceBlock82KeysPart1Item3 rfl))))

private theorem case5SourceBlock82RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry284.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry292.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry305.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry269.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry279.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart2Item0 : case5RowOk ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart2Item0 : decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock82RowsPart2Item1 : case5RowOk ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart2Item1 : decide (((82,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock82RowsPart2Item2 : case5RowOk ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart2Item2 : decide (((82,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305 (by decide))

theorem case5SourceBlock82RowsPart2Item3 : case5RowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart2Item3 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock82RowsPart2 : case5RowsForBlock82Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part2, List.all_cons, List.all_nil, case5SourceBlock82RowsPart2Item0, case5SourceBlock82RowsPart2Item1, case5SourceBlock82RowsPart2Item2, case5SourceBlock82RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart2 :
    case5RowsForBlock82Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart2Item0 (case5BoolAndTrue case5SourceBlock82KeysPart2Item1 (case5BoolAndTrue case5SourceBlock82KeysPart2Item2 (case5BoolAndTrue case5SourceBlock82KeysPart2Item3 rfl))))

theorem case5SourceBlock82RowsPart3Item0 : case5RowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart3Item0 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock82RowsPart3Item1 : case5RowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart3Item1 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock82RowsPart3Item2 : case5RowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart3Item2 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock82RowsPart3Item3 : case5RowOk ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart3Item3 : decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock82RowsPart3 : case5RowsForBlock82Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part3, List.all_cons, List.all_nil, case5SourceBlock82RowsPart3Item0, case5SourceBlock82RowsPart3Item1, case5SourceBlock82RowsPart3Item2, case5SourceBlock82RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart3 :
    case5RowsForBlock82Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart3Item0 (case5BoolAndTrue case5SourceBlock82KeysPart3Item1 (case5BoolAndTrue case5SourceBlock82KeysPart3Item2 (case5BoolAndTrue case5SourceBlock82KeysPart3Item3 rfl))))

private theorem case5SourceBlock82RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry285.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry293.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry306.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry272.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry276.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry280.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry286.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry294.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart4Item0 : case5RowOk ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart4Item0 : decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock82RowsPart4Item1 : case5RowOk ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart4Item1 : decide (((82,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock82RowsPart4Item2 : case5RowOk ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart4Item2 : decide (((82,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306 (by decide))

theorem case5SourceBlock82RowsPart4Item3 : case5RowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart4Item3 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock82RowsPart4 : case5RowsForBlock82Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part4, List.all_cons, List.all_nil, case5SourceBlock82RowsPart4Item0, case5SourceBlock82RowsPart4Item1, case5SourceBlock82RowsPart4Item2, case5SourceBlock82RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart4 :
    case5RowsForBlock82Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart4Item0 (case5BoolAndTrue case5SourceBlock82KeysPart4Item1 (case5BoolAndTrue case5SourceBlock82KeysPart4Item2 (case5BoolAndTrue case5SourceBlock82KeysPart4Item3 rfl))))

theorem case5SourceBlock82RowsPart5Item0 : case5RowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart5Item0 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock82RowsPart5Item1 : case5RowOk ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart5Item1 : decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock82RowsPart5Item2 : case5RowOk ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart5Item2 : decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock82RowsPart5Item3 : case5RowOk ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart5Item3 : decide (((82,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock82RowsPart5 : case5RowsForBlock82Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part5, List.all_cons, List.all_nil, case5SourceBlock82RowsPart5Item0, case5SourceBlock82RowsPart5Item1, case5SourceBlock82RowsPart5Item2, case5SourceBlock82RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart5 :
    case5RowsForBlock82Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart5Item0 (case5BoolAndTrue case5SourceBlock82KeysPart5Item1 (case5BoolAndTrue case5SourceBlock82KeysPart5Item2 (case5BoolAndTrue case5SourceBlock82KeysPart5Item3 rfl))))

private theorem case5SourceBlock82RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry307.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry281.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry287.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry295.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry308.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry296.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry309.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry288.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart6Item0 : case5RowOk ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart6Item0 : decide (((82,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307 (by decide))

theorem case5SourceBlock82RowsPart6Item1 : case5RowOk ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart6Item1 : decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock82RowsPart6Item2 : case5RowOk ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart6Item2 : decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock82RowsPart6Item3 : case5RowOk ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart6Item3 : decide (((82,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock82RowsPart6 : case5RowsForBlock82Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part6, List.all_cons, List.all_nil, case5SourceBlock82RowsPart6Item0, case5SourceBlock82RowsPart6Item1, case5SourceBlock82RowsPart6Item2, case5SourceBlock82RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart6 :
    case5RowsForBlock82Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart6Item0 (case5BoolAndTrue case5SourceBlock82KeysPart6Item1 (case5BoolAndTrue case5SourceBlock82KeysPart6Item2 (case5BoolAndTrue case5SourceBlock82KeysPart6Item3 rfl))))

theorem case5SourceBlock82RowsPart7Item0 : case5RowOk ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart7Item0 : decide (((82,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308 (by decide))

theorem case5SourceBlock82RowsPart7Item1 : case5RowOk ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart7Item1 : decide (((82,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock82RowsPart7Item2 : case5RowOk ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart7Item2 : decide (((82,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309 (by decide))

theorem case5SourceBlock82RowsPart7Item3 : case5RowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart7Item3 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock82RowsPart7 : case5RowsForBlock82Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part7, List.all_cons, List.all_nil, case5SourceBlock82RowsPart7Item0, case5SourceBlock82RowsPart7Item1, case5SourceBlock82RowsPart7Item2, case5SourceBlock82RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart7 :
    case5RowsForBlock82Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart7Item0 (case5BoolAndTrue case5SourceBlock82KeysPart7Item1 (case5BoolAndTrue case5SourceBlock82KeysPart7Item2 (case5BoolAndTrue case5SourceBlock82KeysPart7Item3 rfl))))

private theorem case5SourceBlock82RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry297.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry298.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry310.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry311.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry299.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry312.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart8Item0 : case5RowOk ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart8Item0 : decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock82RowsPart8Item1 : case5RowOk ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart8Item1 : decide (((82,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock82RowsPart8Item2 : case5RowOk ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart8Item2 : decide (((82,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock82RowsPart8Item3 : case5RowOk ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart8Item3 : decide (((82,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock82RowsPart8 : case5RowsForBlock82Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part8, List.all_cons, List.all_nil, case5SourceBlock82RowsPart8Item0, case5SourceBlock82RowsPart8Item1, case5SourceBlock82RowsPart8Item2, case5SourceBlock82RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart8 :
    case5RowsForBlock82Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart8Item0 (case5BoolAndTrue case5SourceBlock82KeysPart8Item1 (case5BoolAndTrue case5SourceBlock82KeysPart8Item2 (case5BoolAndTrue case5SourceBlock82KeysPart8Item3 rfl))))

theorem case5SourceBlock82RowsPart9Item0 : case5RowOk ((82,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart9Item0 : decide (((82,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311 (by decide))

theorem case5SourceBlock82RowsPart9Item1 : case5RowOk ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart9Item1 : decide (((82,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock82RowsPart9Item2 : case5RowOk ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart9Item2 : decide (((82,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock82RowsPart9Item3 : case5RowOk ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart9Item3 : decide (((82,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock82RowsPart9 : case5RowsForBlock82Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part9, List.all_cons, List.all_nil, case5SourceBlock82RowsPart9Item0, case5SourceBlock82RowsPart9Item1, case5SourceBlock82RowsPart9Item2, case5SourceBlock82RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart9 :
    case5RowsForBlock82Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart9Item0 (case5BoolAndTrue case5SourceBlock82KeysPart9Item1 (case5BoolAndTrue case5SourceBlock82KeysPart9Item2 (case5BoolAndTrue case5SourceBlock82KeysPart9Item3 rfl))))

private theorem case5SourceBlock82RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry313.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry314.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry315.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry316.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry317.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry273.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry282.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart10Item0 : case5RowOk ((82,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart10Item0 : decide (((82,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313 (by decide))

theorem case5SourceBlock82RowsPart10Item1 : case5RowOk ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart10Item1 : decide (((82,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock82RowsPart10Item2 : case5RowOk ((82,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart10Item2 : decide (((82,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315 (by decide))

theorem case5SourceBlock82RowsPart10Item3 : case5RowOk ((82,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart10Item3 : decide (((82,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock82RowsPart10 : case5RowsForBlock82Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part10, List.all_cons, List.all_nil, case5SourceBlock82RowsPart10Item0, case5SourceBlock82RowsPart10Item1, case5SourceBlock82RowsPart10Item2, case5SourceBlock82RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart10 :
    case5RowsForBlock82Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart10Item0 (case5BoolAndTrue case5SourceBlock82KeysPart10Item1 (case5BoolAndTrue case5SourceBlock82KeysPart10Item2 (case5BoolAndTrue case5SourceBlock82KeysPart10Item3 rfl))))

theorem case5SourceBlock82RowsPart11Item0 : case5RowOk ((82,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart11Item0 : decide (((82,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317 (by decide))

theorem case5SourceBlock82RowsPart11Item1 : case5RowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart11Item1 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock82RowsPart11Item2 : case5RowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart11Item2 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock82RowsPart11Item3 : case5RowOk ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart11Item3 : decide (((82,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock82RowsPart11 : case5RowsForBlock82Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part11, List.all_cons, List.all_nil, case5SourceBlock82RowsPart11Item0, case5SourceBlock82RowsPart11Item1, case5SourceBlock82RowsPart11Item2, case5SourceBlock82RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart11 :
    case5RowsForBlock82Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart11Item0 (case5BoolAndTrue case5SourceBlock82KeysPart11Item1 (case5BoolAndTrue case5SourceBlock82KeysPart11Item2 (case5BoolAndTrue case5SourceBlock82KeysPart11Item3 rfl))))

private theorem case5SourceBlock82RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry290.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry301.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry318.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry283.2))) && (((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry291.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry302.2)) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry319.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry303.2)))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart12Item0 : case5RowOk ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock82KeysPart12Item0 : decide (((82,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock82RowsPart12Item1 : case5RowOk ((82,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock82KeysPart12Item1 : decide (((82,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301 (by decide))

theorem case5SourceBlock82RowsPart12Item2 : case5RowOk ((82,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry318 case5BEntryMem318
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock82KeysPart12Item2 : decide (((82,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry318 case5BEntryMem318 (by decide))

theorem case5SourceBlock82RowsPart12Item3 : case5RowOk ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock82KeysPart12Item3 : decide (((82,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock82RowsPart12 : case5RowsForBlock82Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part12, List.all_cons, List.all_nil, case5SourceBlock82RowsPart12Item0, case5SourceBlock82RowsPart12Item1, case5SourceBlock82RowsPart12Item2, case5SourceBlock82RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart12 :
    case5RowsForBlock82Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart12Item0 (case5BoolAndTrue case5SourceBlock82KeysPart12Item1 (case5BoolAndTrue case5SourceBlock82KeysPart12Item2 (case5BoolAndTrue case5SourceBlock82KeysPart12Item3 rfl))))

theorem case5SourceBlock82RowsPart13Item0 : case5RowOk ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock82KeysPart13Item0 : decide (((82,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock82RowsPart13Item1 : case5RowOk ((82,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock82KeysPart13Item1 : decide (((82,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302 (by decide))

theorem case5SourceBlock82RowsPart13Item2 : case5RowOk ((82,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry319 case5BEntryMem319
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock82KeysPart13Item2 : decide (((82,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry319 case5BEntryMem319 (by decide))

theorem case5SourceBlock82RowsPart13Item3 : case5RowOk ((82,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock82KeysPart13Item3 : decide (((82,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303 (by decide))

theorem case5SourceBlock82RowsPart13 : case5RowsForBlock82Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part13, List.all_cons, List.all_nil, case5SourceBlock82RowsPart13Item0, case5SourceBlock82RowsPart13Item1, case5SourceBlock82RowsPart13Item2, case5SourceBlock82RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock82KeysPart13 :
    case5RowsForBlock82Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart13Item0 (case5BoolAndTrue case5SourceBlock82KeysPart13Item1 (case5BoolAndTrue case5SourceBlock82KeysPart13Item2 (case5BoolAndTrue case5SourceBlock82KeysPart13Item3 rfl))))

private theorem case5SourceBlock82RowsPart14Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry320.2) && ((sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry304.2) && (sparseRow (case5LookupBlock case5BlockCache 82) case5BEntry321.2))) = true := by decide +kernel

theorem case5SourceBlock82RowsPart14Item0 : case5RowOk ((82,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry320 case5BEntryMem320
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock82RowsPart14Item0_batch).1)
theorem case5SourceBlock82KeysPart14Item0 : decide (((82,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry320 case5BEntryMem320 (by decide))

theorem case5SourceBlock82RowsPart14Item1 : case5RowOk ((82,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart14Item0_batch).2).1)
theorem case5SourceBlock82KeysPart14Item1 : decide (((82,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304 (by decide))

theorem case5SourceBlock82RowsPart14Item2 : case5RowOk ((82,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((82,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry321 case5BEntryMem321
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock82RowsPart14Item0_batch).2).2)
theorem case5SourceBlock82KeysPart14Item2 : decide (((82,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((82,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry321 case5BEntryMem321 (by decide))

theorem case5SourceBlock82RowsPart14 : case5RowsForBlock82Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock82Part14, List.all_cons, List.all_nil, case5SourceBlock82RowsPart14Item0, case5SourceBlock82RowsPart14Item1, case5SourceBlock82RowsPart14Item2, Bool.true_and]

theorem case5SourceBlock82KeysPart14 :
    case5RowsForBlock82Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((82,⟨3,1,2,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((82,⟨3,1,3,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock82KeysPart14Item0 (case5BoolAndTrue case5SourceBlock82KeysPart14Item1 (case5BoolAndTrue case5SourceBlock82KeysPart14Item2 rfl)))

theorem case5SourceBlock82Rows :
    case5RangeCheck case5ActualBlockRowsOK 82 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock82.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock82 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock82RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock82RowsPart0 p hp

theorem case5SourceBlock82Keys :
    case5RangeCheck case5ActualBlockKeysOK 82 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock82.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock82 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock82KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock82KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
