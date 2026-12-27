module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock95Enum :
    case5RangeCheck case5RowBlockCheck 95 1 = true :=
  case5BoundedRows_check 95 (by decide +kernel)

private theorem case5SourceBlock95RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry266.2))) && (((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry268.2)) && ((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry274.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry278.2)))) = true := by decide +kernel

theorem case5SourceBlock95RowsPart0Item0 : case5RowOk ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock95KeysPart0Item0 : decide (((95,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock95RowsPart0Item1 : case5RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock95KeysPart0Item1 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock95RowsPart0Item2 : case5RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock95KeysPart0Item2 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock95RowsPart0Item3 : case5RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock95KeysPart0Item3 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock95RowsPart0 : case5RowsForBlock95Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock95Part0, List.all_cons, List.all_nil, case5SourceBlock95RowsPart0Item0, case5SourceBlock95RowsPart0Item1, case5SourceBlock95RowsPart0Item2, case5SourceBlock95RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock95KeysPart0 :
    case5RowsForBlock95Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock95KeysPart0Item0 (case5BoolAndTrue case5SourceBlock95KeysPart0Item1 (case5BoolAndTrue case5SourceBlock95KeysPart0Item2 (case5BoolAndTrue case5SourceBlock95KeysPart0Item3 rfl))))

theorem case5SourceBlock95RowsPart1Item0 : case5RowOk ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock95KeysPart1Item0 : decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock95RowsPart1Item1 : case5RowOk ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock95KeysPart1Item1 : decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock95RowsPart1Item2 : case5RowOk ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock95KeysPart1Item2 : decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock95RowsPart1Item3 : case5RowOk ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock95KeysPart1Item3 : decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock95RowsPart1 : case5RowsForBlock95Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock95Part1, List.all_cons, List.all_nil, case5SourceBlock95RowsPart1Item0, case5SourceBlock95RowsPart1Item1, case5SourceBlock95RowsPart1Item2, case5SourceBlock95RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock95KeysPart1 :
    case5RowsForBlock95Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock95KeysPart1Item0 (case5BoolAndTrue case5SourceBlock95KeysPart1Item1 (case5BoolAndTrue case5SourceBlock95KeysPart1Item2 (case5BoolAndTrue case5SourceBlock95KeysPart1Item3 rfl))))

private theorem case5SourceBlock95RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry270.2)) && ((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry275.2))) && (((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry272.2)) && ((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry276.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry280.2)))) = true := by decide +kernel

theorem case5SourceBlock95RowsPart2Item0 : case5RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock95KeysPart2Item0 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock95RowsPart2Item1 : case5RowOk ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock95KeysPart2Item1 : decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock95RowsPart2Item2 : case5RowOk ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock95KeysPart2Item2 : decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock95RowsPart2Item3 : case5RowOk ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock95KeysPart2Item3 : decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock95RowsPart2 : case5RowsForBlock95Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock95Part2, List.all_cons, List.all_nil, case5SourceBlock95RowsPart2Item0, case5SourceBlock95RowsPart2Item1, case5SourceBlock95RowsPart2Item2, case5SourceBlock95RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock95KeysPart2 :
    case5RowsForBlock95Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock95KeysPart2Item0 (case5BoolAndTrue case5SourceBlock95KeysPart2Item1 (case5BoolAndTrue case5SourceBlock95KeysPart2Item2 (case5BoolAndTrue case5SourceBlock95KeysPart2Item3 rfl))))

theorem case5SourceBlock95RowsPart3Item0 : case5RowOk ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock95KeysPart3Item0 : decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock95RowsPart3Item1 : case5RowOk ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock95KeysPart3Item1 : decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock95RowsPart3Item2 : case5RowOk ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock95KeysPart3Item2 : decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock95RowsPart3Item3 : case5RowOk ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock95KeysPart3Item3 : decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock95RowsPart3 : case5RowsForBlock95Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock95Part3, List.all_cons, List.all_nil, case5SourceBlock95RowsPart3Item0, case5SourceBlock95RowsPart3Item1, case5SourceBlock95RowsPart3Item2, case5SourceBlock95RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock95KeysPart3 :
    case5RowsForBlock95Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock95KeysPart3Item0 (case5BoolAndTrue case5SourceBlock95KeysPart3Item1 (case5BoolAndTrue case5SourceBlock95KeysPart3Item2 (case5BoolAndTrue case5SourceBlock95KeysPart3Item3 rfl))))

private theorem case5SourceBlock95RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry288.2)) && ((sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 95) case5BEntry273.2))) = true := by decide +kernel

theorem case5SourceBlock95RowsPart4Item0 : case5RowOk ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart4Item0_batch).1).1)
theorem case5SourceBlock95KeysPart4Item0 : decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock95RowsPart4Item1 : case5RowOk ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart4Item0_batch).1).2)
theorem case5SourceBlock95KeysPart4Item1 : decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock95RowsPart4Item2 : case5RowOk ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart4Item0_batch).2).1)
theorem case5SourceBlock95KeysPart4Item2 : decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock95RowsPart4Item3 : case5RowOk ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock95RowsPart4Item0_batch).2).2)
theorem case5SourceBlock95KeysPart4Item3 : decide (((95,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((95,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock95RowsPart4 : case5RowsForBlock95Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock95Part4, List.all_cons, List.all_nil, case5SourceBlock95RowsPart4Item0, case5SourceBlock95RowsPart4Item1, case5SourceBlock95RowsPart4Item2, case5SourceBlock95RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock95KeysPart4 :
    case5RowsForBlock95Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((95,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock95KeysPart4Item0 (case5BoolAndTrue case5SourceBlock95KeysPart4Item1 (case5BoolAndTrue case5SourceBlock95KeysPart4Item2 (case5BoolAndTrue case5SourceBlock95KeysPart4Item3 rfl))))

theorem case5SourceBlock95Rows :
    case5RangeCheck case5ActualBlockRowsOK 95 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock95.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock95RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock95RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock95RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock95RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock95RowsPart0 p hp

theorem case5SourceBlock95Keys :
    case5RangeCheck case5ActualBlockKeysOK 95 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock95.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock95 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock95KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock95KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock95KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock95KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock95KeysPart0 p hp


theorem case5SourceBlock96Enum :
    case5RangeCheck case5RowBlockCheck 96 1 = true :=
  case5BoundedRows_check 96 (by decide +kernel)

private theorem case5SourceBlock96RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock96RowsPart0Item0 : case5RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock96KeysPart0Item0 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock96RowsPart0Item1 : case5RowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock96KeysPart0Item1 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock96RowsPart0Item2 : case5RowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock96KeysPart0Item2 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock96RowsPart0Item3 : case5RowOk ((96,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock96KeysPart0Item3 : decide (((96,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock96RowsPart0 : case5RowsForBlock96Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part0, List.all_cons, List.all_nil, case5SourceBlock96RowsPart0Item0, case5SourceBlock96RowsPart0Item1, case5SourceBlock96RowsPart0Item2, case5SourceBlock96RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart0 :
    case5RowsForBlock96Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart0Item0 (case5BoolAndTrue case5SourceBlock96KeysPart0Item1 (case5BoolAndTrue case5SourceBlock96KeysPart0Item2 (case5BoolAndTrue case5SourceBlock96KeysPart0Item3 rfl))))

theorem case5SourceBlock96RowsPart1Item0 : case5RowOk ((96,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock96KeysPart1Item0 : decide (((96,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock96RowsPart1Item1 : case5RowOk ((96,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock96KeysPart1Item1 : decide (((96,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock96RowsPart1Item2 : case5RowOk ((96,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock96KeysPart1Item2 : decide (((96,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock96RowsPart1Item3 : case5RowOk ((96,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock96KeysPart1Item3 : decide (((96,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock96RowsPart1 : case5RowsForBlock96Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part1, List.all_cons, List.all_nil, case5SourceBlock96RowsPart1Item0, case5SourceBlock96RowsPart1Item1, case5SourceBlock96RowsPart1Item2, case5SourceBlock96RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart1 :
    case5RowsForBlock96Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart1Item0 (case5BoolAndTrue case5SourceBlock96KeysPart1Item1 (case5BoolAndTrue case5SourceBlock96KeysPart1Item2 (case5BoolAndTrue case5SourceBlock96KeysPart1Item3 rfl))))

private theorem case5SourceBlock96RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry270.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry275.2))) && (((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry285.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry276.2)))) = true := by decide +kernel

theorem case5SourceBlock96RowsPart2Item0 : case5RowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock96KeysPart2Item0 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock96RowsPart2Item1 : case5RowOk ((96,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock96KeysPart2Item1 : decide (((96,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock96RowsPart2Item2 : case5RowOk ((96,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock96KeysPart2Item2 : decide (((96,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock96RowsPart2Item3 : case5RowOk ((96,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock96KeysPart2Item3 : decide (((96,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock96RowsPart2 : case5RowsForBlock96Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part2, List.all_cons, List.all_nil, case5SourceBlock96RowsPart2Item0, case5SourceBlock96RowsPart2Item1, case5SourceBlock96RowsPart2Item2, case5SourceBlock96RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart2 :
    case5RowsForBlock96Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart2Item0 (case5BoolAndTrue case5SourceBlock96KeysPart2Item1 (case5BoolAndTrue case5SourceBlock96KeysPart2Item2 (case5BoolAndTrue case5SourceBlock96KeysPart2Item3 rfl))))

theorem case5SourceBlock96RowsPart3Item0 : case5RowOk ((96,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock96KeysPart3Item0 : decide (((96,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock96RowsPart3Item1 : case5RowOk ((96,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock96KeysPart3Item1 : decide (((96,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock96RowsPart3Item2 : case5RowOk ((96,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock96KeysPart3Item2 : decide (((96,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock96RowsPart3Item3 : case5RowOk ((96,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock96KeysPart3Item3 : decide (((96,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock96RowsPart3 : case5RowsForBlock96Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part3, List.all_cons, List.all_nil, case5SourceBlock96RowsPart3Item0, case5SourceBlock96RowsPart3Item1, case5SourceBlock96RowsPart3Item2, case5SourceBlock96RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart3 :
    case5RowsForBlock96Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart3Item0 (case5BoolAndTrue case5SourceBlock96KeysPart3Item1 (case5BoolAndTrue case5SourceBlock96KeysPart3Item2 (case5BoolAndTrue case5SourceBlock96KeysPart3Item3 rfl))))

private theorem case5SourceBlock96RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry286.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry287.2))) && (((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry289.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry298.2)))) = true := by decide +kernel

theorem case5SourceBlock96RowsPart4Item0 : case5RowOk ((96,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock96KeysPart4Item0 : decide (((96,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock96RowsPart4Item1 : case5RowOk ((96,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock96KeysPart4Item1 : decide (((96,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock96RowsPart4Item2 : case5RowOk ((96,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock96KeysPart4Item2 : decide (((96,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock96RowsPart4Item3 : case5RowOk ((96,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock96KeysPart4Item3 : decide (((96,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock96RowsPart4 : case5RowsForBlock96Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part4, List.all_cons, List.all_nil, case5SourceBlock96RowsPart4Item0, case5SourceBlock96RowsPart4Item1, case5SourceBlock96RowsPart4Item2, case5SourceBlock96RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart4 :
    case5RowsForBlock96Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart4Item0 (case5BoolAndTrue case5SourceBlock96KeysPart4Item1 (case5BoolAndTrue case5SourceBlock96KeysPart4Item2 (case5BoolAndTrue case5SourceBlock96KeysPart4Item3 rfl))))

theorem case5SourceBlock96RowsPart5Item0 : case5RowOk ((96,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock96KeysPart5Item0 : decide (((96,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock96RowsPart5Item1 : case5RowOk ((96,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock96KeysPart5Item1 : decide (((96,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock96RowsPart5Item2 : case5RowOk ((96,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock96KeysPart5Item2 : decide (((96,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock96RowsPart5Item3 : case5RowOk ((96,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock96KeysPart5Item3 : decide (((96,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock96RowsPart5 : case5RowsForBlock96Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part5, List.all_cons, List.all_nil, case5SourceBlock96RowsPart5Item0, case5SourceBlock96RowsPart5Item1, case5SourceBlock96RowsPart5Item2, case5SourceBlock96RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart5 :
    case5RowsForBlock96Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart5Item0 (case5BoolAndTrue case5SourceBlock96KeysPart5Item1 (case5BoolAndTrue case5SourceBlock96KeysPart5Item2 (case5BoolAndTrue case5SourceBlock96KeysPart5Item3 rfl))))

private theorem case5SourceBlock96RowsPart6Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry299.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry300.2)) && ((sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry273.2) && (sparseRow (case5LookupBlock case5BlockCache 96) case5BEntry277.2))) = true := by decide +kernel

theorem case5SourceBlock96RowsPart6Item0 : case5RowOk ((96,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart6Item0_batch).1).1)
theorem case5SourceBlock96KeysPart6Item0 : decide (((96,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock96RowsPart6Item1 : case5RowOk ((96,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart6Item0_batch).1).2)
theorem case5SourceBlock96KeysPart6Item1 : decide (((96,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock96RowsPart6Item2 : case5RowOk ((96,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart6Item0_batch).2).1)
theorem case5SourceBlock96KeysPart6Item2 : decide (((96,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock96RowsPart6Item3 : case5RowOk ((96,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((96,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock96RowsPart6Item0_batch).2).2)
theorem case5SourceBlock96KeysPart6Item3 : decide (((96,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((96,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock96RowsPart6 : case5RowsForBlock96Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock96Part6, List.all_cons, List.all_nil, case5SourceBlock96RowsPart6Item0, case5SourceBlock96RowsPart6Item1, case5SourceBlock96RowsPart6Item2, case5SourceBlock96RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock96KeysPart6 :
    case5RowsForBlock96Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((96,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((96,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock96KeysPart6Item0 (case5BoolAndTrue case5SourceBlock96KeysPart6Item1 (case5BoolAndTrue case5SourceBlock96KeysPart6Item2 (case5BoolAndTrue case5SourceBlock96KeysPart6Item3 rfl))))

theorem case5SourceBlock96Rows :
    case5RangeCheck case5ActualBlockRowsOK 96 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock96.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock96RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock96RowsPart0 p hp

theorem case5SourceBlock96Keys :
    case5RangeCheck case5ActualBlockKeysOK 96 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock96.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock96 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock96KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock96KeysPart0 p hp


theorem case5SourceBlock97Enum :
    case5RangeCheck case5RowBlockCheck 97 1 = true :=
  case5BoundedRows_check 97 (by decide +kernel)

private theorem case5SourceBlock97RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry284.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart0Item0 : case5RowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock97KeysPart0Item0 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock97RowsPart0Item1 : case5RowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock97KeysPart0Item1 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock97RowsPart0Item2 : case5RowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock97KeysPart0Item2 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock97RowsPart0Item3 : case5RowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock97KeysPart0Item3 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock97RowsPart0 : case5RowsForBlock97Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part0, List.all_cons, List.all_nil, case5SourceBlock97RowsPart0Item0, case5SourceBlock97RowsPart0Item1, case5SourceBlock97RowsPart0Item2, case5SourceBlock97RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart0 :
    case5RowsForBlock97Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart0Item0 (case5BoolAndTrue case5SourceBlock97KeysPart0Item1 (case5BoolAndTrue case5SourceBlock97KeysPart0Item2 (case5BoolAndTrue case5SourceBlock97KeysPart0Item3 rfl))))

theorem case5SourceBlock97RowsPart1Item0 : case5RowOk ((97,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock97KeysPart1Item0 : decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock97RowsPart1Item1 : case5RowOk ((97,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock97KeysPart1Item1 : decide (((97,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock97RowsPart1Item2 : case5RowOk ((97,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart1Item2 : decide (((97,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock97RowsPart1Item3 : case5RowOk ((97,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart1Item3 : decide (((97,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock97RowsPart1 : case5RowsForBlock97Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part1, List.all_cons, List.all_nil, case5SourceBlock97RowsPart1Item0, case5SourceBlock97RowsPart1Item1, case5SourceBlock97RowsPart1Item2, case5SourceBlock97RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart1 :
    case5RowsForBlock97Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart1Item0 (case5BoolAndTrue case5SourceBlock97KeysPart1Item1 (case5BoolAndTrue case5SourceBlock97KeysPart1Item2 (case5BoolAndTrue case5SourceBlock97KeysPart1Item3 rfl))))

private theorem case5SourceBlock97RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry292.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry271.2))) && (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry279.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry285.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry293.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart2Item0 : case5RowOk ((97,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock97KeysPart2Item0 : decide (((97,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock97RowsPart2Item1 : case5RowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock97KeysPart2Item1 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock97RowsPart2Item2 : case5RowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock97KeysPart2Item2 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock97RowsPart2Item3 : case5RowOk ((97,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock97KeysPart2Item3 : decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock97RowsPart2 : case5RowsForBlock97Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part2, List.all_cons, List.all_nil, case5SourceBlock97RowsPart2Item0, case5SourceBlock97RowsPart2Item1, case5SourceBlock97RowsPart2Item2, case5SourceBlock97RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart2 :
    case5RowsForBlock97Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart2Item0 (case5BoolAndTrue case5SourceBlock97KeysPart2Item1 (case5BoolAndTrue case5SourceBlock97KeysPart2Item2 (case5BoolAndTrue case5SourceBlock97KeysPart2Item3 rfl))))

theorem case5SourceBlock97RowsPart3Item0 : case5RowOk ((97,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock97KeysPart3Item0 : decide (((97,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock97RowsPart3Item1 : case5RowOk ((97,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock97KeysPart3Item1 : decide (((97,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock97RowsPart3Item2 : case5RowOk ((97,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart3Item2 : decide (((97,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock97RowsPart3Item3 : case5RowOk ((97,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart3Item3 : decide (((97,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock97RowsPart3 : case5RowsForBlock97Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part3, List.all_cons, List.all_nil, case5SourceBlock97RowsPart3Item0, case5SourceBlock97RowsPart3Item1, case5SourceBlock97RowsPart3Item2, case5SourceBlock97RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart3 :
    case5RowsForBlock97Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart3Item0 (case5BoolAndTrue case5SourceBlock97KeysPart3Item1 (case5BoolAndTrue case5SourceBlock97KeysPart3Item2 (case5BoolAndTrue case5SourceBlock97KeysPart3Item3 rfl))))

private theorem case5SourceBlock97RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry286.2))) && (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry294.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry281.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry287.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry295.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart4Item0 : case5RowOk ((97,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock97KeysPart4Item0 : decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock97RowsPart4Item1 : case5RowOk ((97,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock97KeysPart4Item1 : decide (((97,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock97RowsPart4Item2 : case5RowOk ((97,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock97KeysPart4Item2 : decide (((97,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock97RowsPart4Item3 : case5RowOk ((97,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock97KeysPart4Item3 : decide (((97,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock97RowsPart4 : case5RowsForBlock97Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part4, List.all_cons, List.all_nil, case5SourceBlock97RowsPart4Item0, case5SourceBlock97RowsPart4Item1, case5SourceBlock97RowsPart4Item2, case5SourceBlock97RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart4 :
    case5RowsForBlock97Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart4Item0 (case5BoolAndTrue case5SourceBlock97KeysPart4Item1 (case5BoolAndTrue case5SourceBlock97KeysPart4Item2 (case5BoolAndTrue case5SourceBlock97KeysPart4Item3 rfl))))

theorem case5SourceBlock97RowsPart5Item0 : case5RowOk ((97,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock97KeysPart5Item0 : decide (((97,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock97RowsPart5Item1 : case5RowOk ((97,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock97KeysPart5Item1 : decide (((97,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock97RowsPart5Item2 : case5RowOk ((97,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart5Item2 : decide (((97,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock97RowsPart5Item3 : case5RowOk ((97,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart5Item3 : decide (((97,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock97RowsPart5 : case5RowsForBlock97Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part5, List.all_cons, List.all_nil, case5SourceBlock97RowsPart5Item0, case5SourceBlock97RowsPart5Item1, case5SourceBlock97RowsPart5Item2, case5SourceBlock97RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart5 :
    case5RowsForBlock97Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart5Item0 (case5BoolAndTrue case5SourceBlock97KeysPart5Item1 (case5BoolAndTrue case5SourceBlock97KeysPart5Item2 (case5BoolAndTrue case5SourceBlock97KeysPart5Item3 rfl))))

private theorem case5SourceBlock97RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry296.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry288.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry297.2))) && (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry298.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry310.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry311.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry299.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart6Item0 : case5RowOk ((97,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock97KeysPart6Item0 : decide (((97,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock97RowsPart6Item1 : case5RowOk ((97,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock97KeysPart6Item1 : decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock97RowsPart6Item2 : case5RowOk ((97,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock97KeysPart6Item2 : decide (((97,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock97RowsPart6Item3 : case5RowOk ((97,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock97KeysPart6Item3 : decide (((97,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock97RowsPart6 : case5RowsForBlock97Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part6, List.all_cons, List.all_nil, case5SourceBlock97RowsPart6Item0, case5SourceBlock97RowsPart6Item1, case5SourceBlock97RowsPart6Item2, case5SourceBlock97RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart6 :
    case5RowsForBlock97Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart6Item0 (case5BoolAndTrue case5SourceBlock97KeysPart6Item1 (case5BoolAndTrue case5SourceBlock97KeysPart6Item2 (case5BoolAndTrue case5SourceBlock97KeysPart6Item3 rfl))))

theorem case5SourceBlock97RowsPart7Item0 : case5RowOk ((97,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock97KeysPart7Item0 : decide (((97,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock97RowsPart7Item1 : case5RowOk ((97,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock97KeysPart7Item1 : decide (((97,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry310 case5BEntryMem310 (by decide))

theorem case5SourceBlock97RowsPart7Item2 : case5RowOk ((97,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart7Item2 : decide (((97,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry311 case5BEntryMem311 (by decide))

theorem case5SourceBlock97RowsPart7Item3 : case5RowOk ((97,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart7Item3 : decide (((97,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock97RowsPart7 : case5RowsForBlock97Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part7, List.all_cons, List.all_nil, case5SourceBlock97RowsPart7Item0, case5SourceBlock97RowsPart7Item1, case5SourceBlock97RowsPart7Item2, case5SourceBlock97RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart7 :
    case5RowsForBlock97Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart7Item0 (case5BoolAndTrue case5SourceBlock97KeysPart7Item1 (case5BoolAndTrue case5SourceBlock97KeysPart7Item2 (case5BoolAndTrue case5SourceBlock97KeysPart7Item3 rfl))))

private theorem case5SourceBlock97RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry312.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry313.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry314.2))) && (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry315.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry316.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry317.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry336.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart8Item0 : case5RowOk ((97,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock97KeysPart8Item0 : decide (((97,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock97RowsPart8Item1 : case5RowOk ((97,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock97KeysPart8Item1 : decide (((97,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry312 case5BEntryMem312 (by decide))

theorem case5SourceBlock97RowsPart8Item2 : case5RowOk ((97,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock97KeysPart8Item2 : decide (((97,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry313 case5BEntryMem313 (by decide))

theorem case5SourceBlock97RowsPart8Item3 : case5RowOk ((97,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock97KeysPart8Item3 : decide (((97,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry314 case5BEntryMem314 (by decide))

theorem case5SourceBlock97RowsPart8 : case5RowsForBlock97Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part8, List.all_cons, List.all_nil, case5SourceBlock97RowsPart8Item0, case5SourceBlock97RowsPart8Item1, case5SourceBlock97RowsPart8Item2, case5SourceBlock97RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart8 :
    case5RowsForBlock97Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart8Item0 (case5BoolAndTrue case5SourceBlock97KeysPart8Item1 (case5BoolAndTrue case5SourceBlock97KeysPart8Item2 (case5BoolAndTrue case5SourceBlock97KeysPart8Item3 rfl))))

theorem case5SourceBlock97RowsPart9Item0 : case5RowOk ((97,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock97KeysPart9Item0 : decide (((97,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry315 case5BEntryMem315 (by decide))

theorem case5SourceBlock97RowsPart9Item1 : case5RowOk ((97,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock97KeysPart9Item1 : decide (((97,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock97RowsPart9Item2 : case5RowOk ((97,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart9Item2 : decide (((97,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry317 case5BEntryMem317 (by decide))

theorem case5SourceBlock97RowsPart9Item3 : case5RowOk ((97,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart9Item3 : decide (((97,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry336 case5BEntryMem336 (by decide))

theorem case5SourceBlock97RowsPart9 : case5RowsForBlock97Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part9, List.all_cons, List.all_nil, case5SourceBlock97RowsPart9Item0, case5SourceBlock97RowsPart9Item1, case5SourceBlock97RowsPart9Item2, case5SourceBlock97RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart9 :
    case5RowsForBlock97Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart9Item0 (case5BoolAndTrue case5SourceBlock97KeysPart9Item1 (case5BoolAndTrue case5SourceBlock97KeysPart9Item2 (case5BoolAndTrue case5SourceBlock97KeysPart9Item3 rfl))))

private theorem case5SourceBlock97RowsPart10Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry339.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry273.2)) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry277.2) && ((sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry282.2) && (sparseRow (case5LookupBlock case5BlockCache 97) case5BEntry283.2)))) = true := by decide +kernel

theorem case5SourceBlock97RowsPart10Item0 : case5RowOk ((97,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart10Item0_batch).1).1)
theorem case5SourceBlock97KeysPart10Item0 : decide (((97,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry339 case5BEntryMem339 (by decide))

theorem case5SourceBlock97RowsPart10Item1 : case5RowOk ((97,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart10Item0_batch).1).2)
theorem case5SourceBlock97KeysPart10Item1 : decide (((97,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock97RowsPart10Item2 : case5RowOk ((97,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart10Item0_batch).2).1)
theorem case5SourceBlock97KeysPart10Item2 : decide (((97,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock97RowsPart10Item3 : case5RowOk ((97,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock97KeysPart10Item3 : decide (((97,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock97RowsPart10 : case5RowsForBlock97Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part10, List.all_cons, List.all_nil, case5SourceBlock97RowsPart10Item0, case5SourceBlock97RowsPart10Item1, case5SourceBlock97RowsPart10Item2, case5SourceBlock97RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock97KeysPart10 :
    case5RowsForBlock97Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((97,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart10Item0 (case5BoolAndTrue case5SourceBlock97KeysPart10Item1 (case5BoolAndTrue case5SourceBlock97KeysPart10Item2 (case5BoolAndTrue case5SourceBlock97KeysPart10Item3 rfl))))

theorem case5SourceBlock97RowsPart11Item0 : case5RowOk ((97,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((97,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock97RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock97KeysPart11Item0 : decide (((97,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((97,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock97RowsPart11 : case5RowsForBlock97Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock97Part11, List.all_cons, List.all_nil, case5SourceBlock97RowsPart11Item0, Bool.true_and]

theorem case5SourceBlock97KeysPart11 :
    case5RowsForBlock97Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((97,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock97KeysPart11Item0 rfl)

theorem case5SourceBlock97Rows :
    case5RangeCheck case5ActualBlockRowsOK 97 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock97.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock97RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock97RowsPart0 p hp

theorem case5SourceBlock97Keys :
    case5RangeCheck case5ActualBlockKeysOK 97 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock97.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock97 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock97KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock97KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
