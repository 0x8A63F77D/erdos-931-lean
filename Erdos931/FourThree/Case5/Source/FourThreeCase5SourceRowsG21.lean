module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock89Enum :
    case5RangeCheck case5RowBlockCheck 89 1 = true :=
  case5BoundedRows_check 89 (by decide +kernel)

private theorem case5SourceBlock89RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock89RowsPart0Item0 : case5RowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock89KeysPart0Item0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock89RowsPart0Item1 : case5RowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock89KeysPart0Item1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock89RowsPart0Item2 : case5RowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock89KeysPart0Item2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock89RowsPart0Item3 : case5RowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock89KeysPart0Item3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock89RowsPart0 : case5RowsForBlock89Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part0, List.all_cons, List.all_nil, case5SourceBlock89RowsPart0Item0, case5SourceBlock89RowsPart0Item1, case5SourceBlock89RowsPart0Item2, case5SourceBlock89RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart0 :
    case5RowsForBlock89Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart0Item0 (case5BoolAndTrue case5SourceBlock89KeysPart0Item1 (case5BoolAndTrue case5SourceBlock89KeysPart0Item2 (case5BoolAndTrue case5SourceBlock89KeysPart0Item3 rfl))))

theorem case5SourceBlock89RowsPart1Item0 : case5RowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock89KeysPart1Item0 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock89RowsPart1Item1 : case5RowOk ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock89KeysPart1Item1 : decide (((89,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock89RowsPart1Item2 : case5RowOk ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock89KeysPart1Item2 : decide (((89,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock89RowsPart1Item3 : case5RowOk ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock89KeysPart1Item3 : decide (((89,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock89RowsPart1 : case5RowsForBlock89Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part1, List.all_cons, List.all_nil, case5SourceBlock89RowsPart1Item0, case5SourceBlock89RowsPart1Item1, case5SourceBlock89RowsPart1Item2, case5SourceBlock89RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart1 :
    case5RowsForBlock89Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart1Item0 (case5BoolAndTrue case5SourceBlock89KeysPart1Item1 (case5BoolAndTrue case5SourceBlock89KeysPart1Item2 (case5BoolAndTrue case5SourceBlock89KeysPart1Item3 rfl))))

private theorem case5SourceBlock89RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry292.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry271.2))) && (((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry279.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry285.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry293.2)))) = true := by decide +kernel

theorem case5SourceBlock89RowsPart2Item0 : case5RowOk ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock89KeysPart2Item0 : decide (((89,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock89RowsPart2Item1 : case5RowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock89KeysPart2Item1 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock89RowsPart2Item2 : case5RowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock89KeysPart2Item2 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock89RowsPart2Item3 : case5RowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock89KeysPart2Item3 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock89RowsPart2 : case5RowsForBlock89Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part2, List.all_cons, List.all_nil, case5SourceBlock89RowsPart2Item0, case5SourceBlock89RowsPart2Item1, case5SourceBlock89RowsPart2Item2, case5SourceBlock89RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart2 :
    case5RowsForBlock89Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart2Item0 (case5BoolAndTrue case5SourceBlock89KeysPart2Item1 (case5BoolAndTrue case5SourceBlock89KeysPart2Item2 (case5BoolAndTrue case5SourceBlock89KeysPart2Item3 rfl))))

theorem case5SourceBlock89RowsPart3Item0 : case5RowOk ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock89KeysPart3Item0 : decide (((89,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock89RowsPart3Item1 : case5RowOk ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock89KeysPart3Item1 : decide (((89,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock89RowsPart3Item2 : case5RowOk ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock89KeysPart3Item2 : decide (((89,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock89RowsPart3Item3 : case5RowOk ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock89KeysPart3Item3 : decide (((89,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock89RowsPart3 : case5RowsForBlock89Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part3, List.all_cons, List.all_nil, case5SourceBlock89RowsPart3Item0, case5SourceBlock89RowsPart3Item1, case5SourceBlock89RowsPart3Item2, case5SourceBlock89RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart3 :
    case5RowsForBlock89Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart3Item0 (case5BoolAndTrue case5SourceBlock89KeysPart3Item1 (case5BoolAndTrue case5SourceBlock89KeysPart3Item2 (case5BoolAndTrue case5SourceBlock89KeysPart3Item3 rfl))))

private theorem case5SourceBlock89RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry286.2))) && (((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry294.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry281.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry287.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry295.2)))) = true := by decide +kernel

theorem case5SourceBlock89RowsPart4Item0 : case5RowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock89KeysPart4Item0 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock89RowsPart4Item1 : case5RowOk ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock89KeysPart4Item1 : decide (((89,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock89RowsPart4Item2 : case5RowOk ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock89KeysPart4Item2 : decide (((89,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock89RowsPart4Item3 : case5RowOk ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock89KeysPart4Item3 : decide (((89,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock89RowsPart4 : case5RowsForBlock89Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part4, List.all_cons, List.all_nil, case5SourceBlock89RowsPart4Item0, case5SourceBlock89RowsPart4Item1, case5SourceBlock89RowsPart4Item2, case5SourceBlock89RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart4 :
    case5RowsForBlock89Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart4Item0 (case5BoolAndTrue case5SourceBlock89KeysPart4Item1 (case5BoolAndTrue case5SourceBlock89KeysPart4Item2 (case5BoolAndTrue case5SourceBlock89KeysPart4Item3 rfl))))

theorem case5SourceBlock89RowsPart5Item0 : case5RowOk ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock89KeysPart5Item0 : decide (((89,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock89RowsPart5Item1 : case5RowOk ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock89KeysPart5Item1 : decide (((89,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock89RowsPart5Item2 : case5RowOk ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock89KeysPart5Item2 : decide (((89,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock89RowsPart5Item3 : case5RowOk ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock89KeysPart5Item3 : decide (((89,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock89RowsPart5 : case5RowsForBlock89Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part5, List.all_cons, List.all_nil, case5SourceBlock89RowsPart5Item0, case5SourceBlock89RowsPart5Item1, case5SourceBlock89RowsPart5Item2, case5SourceBlock89RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart5 :
    case5RowsForBlock89Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart5Item0 (case5BoolAndTrue case5SourceBlock89KeysPart5Item1 (case5BoolAndTrue case5SourceBlock89KeysPart5Item2 (case5BoolAndTrue case5SourceBlock89KeysPart5Item3 rfl))))

private theorem case5SourceBlock89RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry296.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry288.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry297.2))) && (((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry298.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry310.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry299.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry300.2)))) = true := by decide +kernel

theorem case5SourceBlock89RowsPart6Item0 : case5RowOk ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock89KeysPart6Item0 : decide (((89,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock89RowsPart6Item1 : case5RowOk ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock89KeysPart6Item1 : decide (((89,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock89RowsPart6Item2 : case5RowOk ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock89KeysPart6Item2 : decide (((89,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock89RowsPart6Item3 : case5RowOk ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock89KeysPart6Item3 : decide (((89,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock89RowsPart6 : case5RowsForBlock89Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part6, List.all_cons, List.all_nil, case5SourceBlock89RowsPart6Item0, case5SourceBlock89RowsPart6Item1, case5SourceBlock89RowsPart6Item2, case5SourceBlock89RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart6 :
    case5RowsForBlock89Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart6Item0 (case5BoolAndTrue case5SourceBlock89KeysPart6Item1 (case5BoolAndTrue case5SourceBlock89KeysPart6Item2 (case5BoolAndTrue case5SourceBlock89KeysPart6Item3 rfl))))

theorem case5SourceBlock89RowsPart7Item0 : case5RowOk ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock89KeysPart7Item0 : decide (((89,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock89RowsPart7Item1 : case5RowOk ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock89KeysPart7Item1 : decide (((89,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock89RowsPart7Item2 : case5RowOk ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock89KeysPart7Item2 : decide (((89,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock89RowsPart7Item3 : case5RowOk ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock89KeysPart7Item3 : decide (((89,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock89RowsPart7 : case5RowsForBlock89Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part7, List.all_cons, List.all_nil, case5SourceBlock89RowsPart7Item0, case5SourceBlock89RowsPart7Item1, case5SourceBlock89RowsPart7Item2, case5SourceBlock89RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart7 :
    case5RowsForBlock89Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart7Item0 (case5BoolAndTrue case5SourceBlock89KeysPart7Item1 (case5BoolAndTrue case5SourceBlock89KeysPart7Item2 (case5BoolAndTrue case5SourceBlock89KeysPart7Item3 rfl))))

private theorem case5SourceBlock89RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry312.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry314.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry316.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry273.2))) && (((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry282.2)) && ((sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry290.2) && (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry283.2)))) = true := by decide +kernel

theorem case5SourceBlock89RowsPart8Item0 : case5RowOk ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock89KeysPart8Item0 : decide (((89,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock89RowsPart8Item1 : case5RowOk ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock89KeysPart8Item1 : decide (((89,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock89RowsPart8Item2 : case5RowOk ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock89KeysPart8Item2 : decide (((89,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock89RowsPart8Item3 : case5RowOk ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock89KeysPart8Item3 : decide (((89,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock89RowsPart8 : case5RowsForBlock89Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part8, List.all_cons, List.all_nil, case5SourceBlock89RowsPart8Item0, case5SourceBlock89RowsPart8Item1, case5SourceBlock89RowsPart8Item2, case5SourceBlock89RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart8 :
    case5RowsForBlock89Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart8Item0 (case5BoolAndTrue case5SourceBlock89KeysPart8Item1 (case5BoolAndTrue case5SourceBlock89KeysPart8Item2 (case5BoolAndTrue case5SourceBlock89KeysPart8Item3 rfl))))

theorem case5SourceBlock89RowsPart9Item0 : case5RowOk ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock89KeysPart9Item0 : decide (((89,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock89RowsPart9Item1 : case5RowOk ((89,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock89KeysPart9Item1 : decide (((89,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock89RowsPart9Item2 : case5RowOk ((89,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock89KeysPart9Item2 : decide (((89,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock89RowsPart9Item3 : case5RowOk ((89,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock89RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock89KeysPart9Item3 : decide (((89,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock89RowsPart9 : case5RowsForBlock89Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part9, List.all_cons, List.all_nil, case5SourceBlock89RowsPart9Item0, case5SourceBlock89RowsPart9Item1, case5SourceBlock89RowsPart9Item2, case5SourceBlock89RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock89KeysPart9 :
    case5RowsForBlock89Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((89,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart9Item0 (case5BoolAndTrue case5SourceBlock89KeysPart9Item1 (case5BoolAndTrue case5SourceBlock89KeysPart9Item2 (case5BoolAndTrue case5SourceBlock89KeysPart9Item3 rfl))))

private theorem case5SourceBlock89RowsPart10Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 89) case5BEntry291.2) = true := by decide +kernel

theorem case5SourceBlock89RowsPart10Item0 : case5RowOk ((89,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((89,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero case5SourceBlock89RowsPart10Item0_batch)
theorem case5SourceBlock89KeysPart10Item0 : decide (((89,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((89,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock89RowsPart10 : case5RowsForBlock89Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock89Part10, List.all_cons, List.all_nil, case5SourceBlock89RowsPart10Item0, Bool.true_and]

theorem case5SourceBlock89KeysPart10 :
    case5RowsForBlock89Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((89,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock89KeysPart10Item0 rfl)

theorem case5SourceBlock89Rows :
    case5RangeCheck case5ActualBlockRowsOK 89 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock89.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock89 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock89RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock89RowsPart0 p hp

theorem case5SourceBlock89Keys :
    case5RangeCheck case5ActualBlockKeysOK 89 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock89.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock89 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock89KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock89KeysPart0 p hp


theorem case5SourceBlock90Enum :
    case5RangeCheck case5RowBlockCheck 90 1 = true :=
  case5BoundedRows_check 90 (by decide +kernel)

private theorem case5SourceBlock90RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart0Item0 : case5RowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart0Item0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock90RowsPart0Item1 : case5RowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart0Item1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock90RowsPart0Item2 : case5RowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart0Item2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock90RowsPart0Item3 : case5RowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart0Item3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock90RowsPart0 : case5RowsForBlock90Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part0, List.all_cons, List.all_nil, case5SourceBlock90RowsPart0Item0, case5SourceBlock90RowsPart0Item1, case5SourceBlock90RowsPart0Item2, case5SourceBlock90RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart0 :
    case5RowsForBlock90Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart0Item0 (case5BoolAndTrue case5SourceBlock90KeysPart0Item1 (case5BoolAndTrue case5SourceBlock90KeysPart0Item2 (case5BoolAndTrue case5SourceBlock90KeysPart0Item3 rfl))))

theorem case5SourceBlock90RowsPart1Item0 : case5RowOk ((90,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart1Item0 : decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock90RowsPart1Item1 : case5RowOk ((90,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart1Item1 : decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock90RowsPart1Item2 : case5RowOk ((90,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart1Item2 : decide (((90,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock90RowsPart1Item3 : case5RowOk ((90,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart1Item3 : decide (((90,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock90RowsPart1 : case5RowsForBlock90Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part1, List.all_cons, List.all_nil, case5SourceBlock90RowsPart1Item0, case5SourceBlock90RowsPart1Item1, case5SourceBlock90RowsPart1Item2, case5SourceBlock90RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart1 :
    case5RowsForBlock90Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart1Item0 (case5BoolAndTrue case5SourceBlock90KeysPart1Item1 (case5BoolAndTrue case5SourceBlock90KeysPart1Item2 (case5BoolAndTrue case5SourceBlock90KeysPart1Item3 rfl))))

private theorem case5SourceBlock90RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry292.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry305.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry270.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry285.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart2Item0 : case5RowOk ((90,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart2Item0 : decide (((90,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock90RowsPart2Item1 : case5RowOk ((90,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart2Item1 : decide (((90,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry305 case5BEntryMem305 (by decide))

theorem case5SourceBlock90RowsPart2Item2 : case5RowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart2Item2 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock90RowsPart2Item3 : case5RowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart2Item3 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock90RowsPart2 : case5RowsForBlock90Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part2, List.all_cons, List.all_nil, case5SourceBlock90RowsPart2Item0, case5SourceBlock90RowsPart2Item1, case5SourceBlock90RowsPart2Item2, case5SourceBlock90RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart2 :
    case5RowsForBlock90Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart2Item0 (case5BoolAndTrue case5SourceBlock90KeysPart2Item1 (case5BoolAndTrue case5SourceBlock90KeysPart2Item2 (case5BoolAndTrue case5SourceBlock90KeysPart2Item3 rfl))))

theorem case5SourceBlock90RowsPart3Item0 : case5RowOk ((90,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart3Item0 : decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock90RowsPart3Item1 : case5RowOk ((90,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart3Item1 : decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock90RowsPart3Item2 : case5RowOk ((90,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart3Item2 : decide (((90,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock90RowsPart3Item3 : case5RowOk ((90,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart3Item3 : decide (((90,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock90RowsPart3 : case5RowsForBlock90Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part3, List.all_cons, List.all_nil, case5SourceBlock90RowsPart3Item0, case5SourceBlock90RowsPart3Item1, case5SourceBlock90RowsPart3Item2, case5SourceBlock90RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart3 :
    case5RowsForBlock90Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart3Item0 (case5BoolAndTrue case5SourceBlock90KeysPart3Item1 (case5BoolAndTrue case5SourceBlock90KeysPart3Item2 (case5BoolAndTrue case5SourceBlock90KeysPart3Item3 rfl))))

private theorem case5SourceBlock90RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry293.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry306.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry276.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry286.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry294.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry307.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart4Item0 : case5RowOk ((90,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart4Item0 : decide (((90,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock90RowsPart4Item1 : case5RowOk ((90,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart4Item1 : decide (((90,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry306 case5BEntryMem306 (by decide))

theorem case5SourceBlock90RowsPart4Item2 : case5RowOk ((90,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart4Item2 : decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock90RowsPart4Item3 : case5RowOk ((90,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart4Item3 : decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock90RowsPart4 : case5RowsForBlock90Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part4, List.all_cons, List.all_nil, case5SourceBlock90RowsPart4Item0, case5SourceBlock90RowsPart4Item1, case5SourceBlock90RowsPart4Item2, case5SourceBlock90RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart4 :
    case5RowsForBlock90Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart4Item0 (case5BoolAndTrue case5SourceBlock90KeysPart4Item1 (case5BoolAndTrue case5SourceBlock90KeysPart4Item2 (case5BoolAndTrue case5SourceBlock90KeysPart4Item3 rfl))))

theorem case5SourceBlock90RowsPart5Item0 : case5RowOk ((90,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart5Item0 : decide (((90,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock90RowsPart5Item1 : case5RowOk ((90,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart5Item1 : decide (((90,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock90RowsPart5Item2 : case5RowOk ((90,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart5Item2 : decide (((90,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock90RowsPart5Item3 : case5RowOk ((90,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart5Item3 : decide (((90,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry307 case5BEntryMem307 (by decide))

theorem case5SourceBlock90RowsPart5 : case5RowsForBlock90Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part5, List.all_cons, List.all_nil, case5SourceBlock90RowsPart5Item0, case5SourceBlock90RowsPart5Item1, case5SourceBlock90RowsPart5Item2, case5SourceBlock90RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart5 :
    case5RowsForBlock90Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart5Item0 (case5BoolAndTrue case5SourceBlock90KeysPart5Item1 (case5BoolAndTrue case5SourceBlock90KeysPart5Item2 (case5BoolAndTrue case5SourceBlock90KeysPart5Item3 rfl))))

private theorem case5SourceBlock90RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry287.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry295.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry308.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry296.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry309.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry289.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart6Item0 : case5RowOk ((90,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart6Item0 : decide (((90,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock90RowsPart6Item1 : case5RowOk ((90,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart6Item1 : decide (((90,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock90RowsPart6Item2 : case5RowOk ((90,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart6Item2 : decide (((90,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock90RowsPart6Item3 : case5RowOk ((90,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart6Item3 : decide (((90,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry308 case5BEntryMem308 (by decide))

theorem case5SourceBlock90RowsPart6 : case5RowsForBlock90Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part6, List.all_cons, List.all_nil, case5SourceBlock90RowsPart6Item0, case5SourceBlock90RowsPart6Item1, case5SourceBlock90RowsPart6Item2, case5SourceBlock90RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart6 :
    case5RowsForBlock90Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart6Item0 (case5BoolAndTrue case5SourceBlock90KeysPart6Item1 (case5BoolAndTrue case5SourceBlock90KeysPart6Item2 (case5BoolAndTrue case5SourceBlock90KeysPart6Item3 rfl))))

theorem case5SourceBlock90RowsPart7Item0 : case5RowOk ((90,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart7Item0 : decide (((90,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock90RowsPart7Item1 : case5RowOk ((90,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart7Item1 : decide (((90,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry309 case5BEntryMem309 (by decide))

theorem case5SourceBlock90RowsPart7Item2 : case5RowOk ((90,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart7Item2 : decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock90RowsPart7Item3 : case5RowOk ((90,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart7Item3 : decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock90RowsPart7 : case5RowsForBlock90Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part7, List.all_cons, List.all_nil, case5SourceBlock90RowsPart7Item0, case5SourceBlock90RowsPart7Item1, case5SourceBlock90RowsPart7Item2, case5SourceBlock90RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart7 :
    case5RowsForBlock90Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart7Item0 (case5BoolAndTrue case5SourceBlock90KeysPart7Item1 (case5BoolAndTrue case5SourceBlock90KeysPart7Item2 (case5BoolAndTrue case5SourceBlock90KeysPart7Item3 rfl))))

private theorem case5SourceBlock90RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry298.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry310.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry311.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry328.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry299.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry312.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart8Item0 : case5RowOk ((90,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart8Item0 : decide (((90,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock90RowsPart8Item1 : case5RowOk ((90,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart8Item1 : decide (((90,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock90RowsPart8Item2 : case5RowOk ((90,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart8Item2 : decide (((90,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock90RowsPart8Item3 : case5RowOk ((90,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart8Item3 : decide (((90,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311 (by decide))

theorem case5SourceBlock90RowsPart8 : case5RowsForBlock90Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part8, List.all_cons, List.all_nil, case5SourceBlock90RowsPart8Item0, case5SourceBlock90RowsPart8Item1, case5SourceBlock90RowsPart8Item2, case5SourceBlock90RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart8 :
    case5RowsForBlock90Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart8Item0 (case5BoolAndTrue case5SourceBlock90KeysPart8Item1 (case5BoolAndTrue case5SourceBlock90KeysPart8Item2 (case5BoolAndTrue case5SourceBlock90KeysPart8Item3 rfl))))

theorem case5SourceBlock90RowsPart9Item0 : case5RowOk ((90,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry328 case5BEntryMem328
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart9Item0 : decide (((90,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry328 case5BEntryMem328 (by decide))

theorem case5SourceBlock90RowsPart9Item1 : case5RowOk ((90,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart9Item1 : decide (((90,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock90RowsPart9Item2 : case5RowOk ((90,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart9Item2 : decide (((90,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock90RowsPart9Item3 : case5RowOk ((90,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart9Item3 : decide (((90,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock90RowsPart9 : case5RowsForBlock90Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part9, List.all_cons, List.all_nil, case5SourceBlock90RowsPart9Item0, case5SourceBlock90RowsPart9Item1, case5SourceBlock90RowsPart9Item2, case5SourceBlock90RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart9 :
    case5RowsForBlock90Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart9Item0 (case5BoolAndTrue case5SourceBlock90KeysPart9Item1 (case5BoolAndTrue case5SourceBlock90KeysPart9Item2 (case5BoolAndTrue case5SourceBlock90KeysPart9Item3 rfl))))

private theorem case5SourceBlock90RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry313.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry330.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry314.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry315.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry332.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry334.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry316.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry317.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart10Item0 : case5RowOk ((90,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart10Item0 : decide (((90,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313 (by decide))

theorem case5SourceBlock90RowsPart10Item1 : case5RowOk ((90,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry330 case5BEntryMem330
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart10Item1 : decide (((90,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry330 case5BEntryMem330 (by decide))

theorem case5SourceBlock90RowsPart10Item2 : case5RowOk ((90,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart10Item2 : decide (((90,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock90RowsPart10Item3 : case5RowOk ((90,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart10Item3 : decide (((90,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315 (by decide))

theorem case5SourceBlock90RowsPart10 : case5RowsForBlock90Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part10, List.all_cons, List.all_nil, case5SourceBlock90RowsPart10Item0, case5SourceBlock90RowsPart10Item1, case5SourceBlock90RowsPart10Item2, case5SourceBlock90RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart10 :
    case5RowsForBlock90Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart10Item0 (case5BoolAndTrue case5SourceBlock90KeysPart10Item1 (case5BoolAndTrue case5SourceBlock90KeysPart10Item2 (case5BoolAndTrue case5SourceBlock90KeysPart10Item3 rfl))))

theorem case5SourceBlock90RowsPart11Item0 : case5RowOk ((90,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry332 case5BEntryMem332
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart11Item0 : decide (((90,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry332 case5BEntryMem332 (by decide))

theorem case5SourceBlock90RowsPart11Item1 : case5RowOk ((90,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry334 case5BEntryMem334
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart11Item1 : decide (((90,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry334 case5BEntryMem334 (by decide))

theorem case5SourceBlock90RowsPart11Item2 : case5RowOk ((90,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart11Item2 : decide (((90,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock90RowsPart11Item3 : case5RowOk ((90,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart11Item3 : decide (((90,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317 (by decide))

theorem case5SourceBlock90RowsPart11 : case5RowsForBlock90Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part11, List.all_cons, List.all_nil, case5SourceBlock90RowsPart11Item0, case5SourceBlock90RowsPart11Item1, case5SourceBlock90RowsPart11Item2, case5SourceBlock90RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart11 :
    case5RowsForBlock90Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart11Item0 (case5BoolAndTrue case5SourceBlock90KeysPart11Item1 (case5BoolAndTrue case5SourceBlock90KeysPart11Item2 (case5BoolAndTrue case5SourceBlock90KeysPart11Item3 rfl))))

private theorem case5SourceBlock90RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry336.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry337.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry339.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry340.2))) && (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry343.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry273.2)) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry282.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart12Item0 : case5RowOk ((90,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock90KeysPart12Item0 : decide (((90,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336 (by decide))

theorem case5SourceBlock90RowsPart12Item1 : case5RowOk ((90,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry337 case5BEntryMem337
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock90KeysPart12Item1 : decide (((90,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry337 case5BEntryMem337 (by decide))

theorem case5SourceBlock90RowsPart12Item2 : case5RowOk ((90,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart12Item2 : decide (((90,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339 (by decide))

theorem case5SourceBlock90RowsPart12Item3 : case5RowOk ((90,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry340 case5BEntryMem340
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart12Item3 : decide (((90,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry340 case5BEntryMem340 (by decide))

theorem case5SourceBlock90RowsPart12 : case5RowsForBlock90Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part12, List.all_cons, List.all_nil, case5SourceBlock90RowsPart12Item0, case5SourceBlock90RowsPart12Item1, case5SourceBlock90RowsPart12Item2, case5SourceBlock90RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart12 :
    case5RowsForBlock90Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart12Item0 (case5BoolAndTrue case5SourceBlock90KeysPart12Item1 (case5BoolAndTrue case5SourceBlock90KeysPart12Item2 (case5BoolAndTrue case5SourceBlock90KeysPart12Item3 rfl))))

theorem case5SourceBlock90RowsPart13Item0 : case5RowOk ((90,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry343 case5BEntryMem343
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock90KeysPart13Item0 : decide (((90,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry343 case5BEntryMem343 (by decide))

theorem case5SourceBlock90RowsPart13Item1 : case5RowOk ((90,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock90KeysPart13Item1 : decide (((90,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock90RowsPart13Item2 : case5RowOk ((90,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart13Item2 : decide (((90,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock90RowsPart13Item3 : case5RowOk ((90,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart13Item3 : decide (((90,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock90RowsPart13 : case5RowsForBlock90Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part13, List.all_cons, List.all_nil, case5SourceBlock90RowsPart13Item0, case5SourceBlock90RowsPart13Item1, case5SourceBlock90RowsPart13Item2, case5SourceBlock90RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart13 :
    case5RowsForBlock90Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart13Item0 (case5BoolAndTrue case5SourceBlock90KeysPart13Item1 (case5BoolAndTrue case5SourceBlock90KeysPart13Item2 (case5BoolAndTrue case5SourceBlock90KeysPart13Item3 rfl))))

private theorem case5SourceBlock90RowsPart14Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry290.2) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry301.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry283.2))) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry291.2) && ((sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry302.2) && (sparseRow (case5LookupBlock case5BlockCache 90) case5BEntry303.2)))) = true := by decide +kernel

theorem case5SourceBlock90RowsPart14Item0 : case5RowOk ((90,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).1).1)
theorem case5SourceBlock90KeysPart14Item0 : decide (((90,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock90RowsPart14Item1 : case5RowOk ((90,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock90KeysPart14Item1 : decide (((90,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301 (by decide))

theorem case5SourceBlock90RowsPart14Item2 : case5RowOk ((90,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock90KeysPart14Item2 : decide (((90,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock90RowsPart14Item3 : case5RowOk ((90,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).2).1)
theorem case5SourceBlock90KeysPart14Item3 : decide (((90,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock90RowsPart14 : case5RowsForBlock90Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part14, List.all_cons, List.all_nil, case5SourceBlock90RowsPart14Item0, case5SourceBlock90RowsPart14Item1, case5SourceBlock90RowsPart14Item2, case5SourceBlock90RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock90KeysPart14 :
    case5RowsForBlock90Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart14Item0 (case5BoolAndTrue case5SourceBlock90KeysPart14Item1 (case5BoolAndTrue case5SourceBlock90KeysPart14Item2 (case5BoolAndTrue case5SourceBlock90KeysPart14Item3 rfl))))

theorem case5SourceBlock90RowsPart15Item0 : case5RowOk ((90,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock90KeysPart15Item0 : decide (((90,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302 (by decide))

theorem case5SourceBlock90RowsPart15Item1 : case5RowOk ((90,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((90,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock90RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock90KeysPart15Item1 : decide (((90,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((90,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303 (by decide))

theorem case5SourceBlock90RowsPart15 : case5RowsForBlock90Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock90Part15, List.all_cons, List.all_nil, case5SourceBlock90RowsPart15Item0, case5SourceBlock90RowsPart15Item1, Bool.true_and]

theorem case5SourceBlock90KeysPart15 :
    case5RowsForBlock90Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((90,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((90,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock90KeysPart15Item0 (case5BoolAndTrue case5SourceBlock90KeysPart15Item1 rfl))

theorem case5SourceBlock90Rows :
    case5RangeCheck case5ActualBlockRowsOK 90 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock90.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock90RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock90RowsPart0 p hp

theorem case5SourceBlock90Keys :
    case5RangeCheck case5ActualBlockKeysOK 90 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock90.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock90 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock90KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock90KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
