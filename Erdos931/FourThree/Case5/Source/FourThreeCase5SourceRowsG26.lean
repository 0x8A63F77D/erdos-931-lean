module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock111Enum :
    case5RangeCheck case5RowBlockCheck 111 1 = true :=
  case5BoundedRows_check 111 (by decide +kernel)

private theorem case5SourceBlock111RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock111RowsPart0Item0 : case5RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock111KeysPart0Item0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock111RowsPart0Item1 : case5RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock111KeysPart0Item1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock111RowsPart0Item2 : case5RowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock111KeysPart0Item2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock111RowsPart0Item3 : case5RowOk ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock111KeysPart0Item3 : decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock111RowsPart0 : case5RowsForBlock111Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part0, List.all_cons, List.all_nil, case5SourceBlock111RowsPart0Item0, case5SourceBlock111RowsPart0Item1, case5SourceBlock111RowsPart0Item2, case5SourceBlock111RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock111KeysPart0 :
    case5RowsForBlock111Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart0Item0 (case5BoolAndTrue case5SourceBlock111KeysPart0Item1 (case5BoolAndTrue case5SourceBlock111KeysPart0Item2 (case5BoolAndTrue case5SourceBlock111KeysPart0Item3 rfl))))

theorem case5SourceBlock111RowsPart1Item0 : case5RowOk ((111,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock111KeysPart1Item0 : decide (((111,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock111RowsPart1Item1 : case5RowOk ((111,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock111KeysPart1Item1 : decide (((111,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock111RowsPart1Item2 : case5RowOk ((111,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock111KeysPart1Item2 : decide (((111,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock111RowsPart1Item3 : case5RowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock111KeysPart1Item3 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock111RowsPart1 : case5RowsForBlock111Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part1, List.all_cons, List.all_nil, case5SourceBlock111RowsPart1Item0, case5SourceBlock111RowsPart1Item1, case5SourceBlock111RowsPart1Item2, case5SourceBlock111RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock111KeysPart1 :
    case5RowsForBlock111Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart1Item0 (case5BoolAndTrue case5SourceBlock111KeysPart1Item1 (case5BoolAndTrue case5SourceBlock111KeysPart1Item2 (case5BoolAndTrue case5SourceBlock111KeysPart1Item3 rfl))))

private theorem case5SourceBlock111RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry279.2))) && (((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry281.2)))) = true := by decide +kernel

theorem case5SourceBlock111RowsPart2Item0 : case5RowOk ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock111KeysPart2Item0 : decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock111RowsPart2Item1 : case5RowOk ((111,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock111KeysPart2Item1 : decide (((111,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock111RowsPart2Item2 : case5RowOk ((111,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock111KeysPart2Item2 : decide (((111,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock111RowsPart2Item3 : case5RowOk ((111,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock111KeysPart2Item3 : decide (((111,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock111RowsPart2 : case5RowsForBlock111Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part2, List.all_cons, List.all_nil, case5SourceBlock111RowsPart2Item0, case5SourceBlock111RowsPart2Item1, case5SourceBlock111RowsPart2Item2, case5SourceBlock111RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock111KeysPart2 :
    case5RowsForBlock111Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart2Item0 (case5BoolAndTrue case5SourceBlock111KeysPart2Item1 (case5BoolAndTrue case5SourceBlock111KeysPart2Item2 (case5BoolAndTrue case5SourceBlock111KeysPart2Item3 rfl))))

theorem case5SourceBlock111RowsPart3Item0 : case5RowOk ((111,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock111KeysPart3Item0 : decide (((111,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock111RowsPart3Item1 : case5RowOk ((111,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock111KeysPart3Item1 : decide (((111,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock111RowsPart3Item2 : case5RowOk ((111,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock111KeysPart3Item2 : decide (((111,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock111RowsPart3Item3 : case5RowOk ((111,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock111KeysPart3Item3 : decide (((111,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock111RowsPart3 : case5RowsForBlock111Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part3, List.all_cons, List.all_nil, case5SourceBlock111RowsPart3Item0, case5SourceBlock111RowsPart3Item1, case5SourceBlock111RowsPart3Item2, case5SourceBlock111RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock111KeysPart3 :
    case5RowsForBlock111Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart3Item0 (case5BoolAndTrue case5SourceBlock111KeysPart3Item1 (case5BoolAndTrue case5SourceBlock111KeysPart3Item2 (case5BoolAndTrue case5SourceBlock111KeysPart3Item3 rfl))))

private theorem case5SourceBlock111RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry288.2) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry297.2))) && (((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry298.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry299.2)) && ((sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 111) case5BEntry316.2)))) = true := by decide +kernel

theorem case5SourceBlock111RowsPart4Item0 : case5RowOk ((111,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).1).1)
theorem case5SourceBlock111KeysPart4Item0 : decide (((111,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock111RowsPart4Item1 : case5RowOk ((111,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock111KeysPart4Item1 : decide (((111,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock111RowsPart4Item2 : case5RowOk ((111,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock111KeysPart4Item2 : decide (((111,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock111RowsPart4Item3 : case5RowOk ((111,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock111KeysPart4Item3 : decide (((111,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock111RowsPart4 : case5RowsForBlock111Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part4, List.all_cons, List.all_nil, case5SourceBlock111RowsPart4Item0, case5SourceBlock111RowsPart4Item1, case5SourceBlock111RowsPart4Item2, case5SourceBlock111RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock111KeysPart4 :
    case5RowsForBlock111Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart4Item0 (case5BoolAndTrue case5SourceBlock111KeysPart4Item1 (case5BoolAndTrue case5SourceBlock111KeysPart4Item2 (case5BoolAndTrue case5SourceBlock111KeysPart4Item3 rfl))))

theorem case5SourceBlock111RowsPart5Item0 : case5RowOk ((111,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock111KeysPart5Item0 : decide (((111,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock111RowsPart5Item1 : case5RowOk ((111,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock111KeysPart5Item1 : decide (((111,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock111RowsPart5Item2 : case5RowOk ((111,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((111,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock111RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock111KeysPart5Item2 : decide (((111,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((111,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry316 case5BEntryMem316 (by decide))

theorem case5SourceBlock111RowsPart5 : case5RowsForBlock111Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock111Part5, List.all_cons, List.all_nil, case5SourceBlock111RowsPart5Item0, case5SourceBlock111RowsPart5Item1, case5SourceBlock111RowsPart5Item2, Bool.true_and]

theorem case5SourceBlock111KeysPart5 :
    case5RowsForBlock111Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((111,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((111,⟨3,1,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock111KeysPart5Item0 (case5BoolAndTrue case5SourceBlock111KeysPart5Item1 (case5BoolAndTrue case5SourceBlock111KeysPart5Item2 rfl)))

theorem case5SourceBlock111Rows :
    case5RangeCheck case5ActualBlockRowsOK 111 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock111.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock111RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock111RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock111RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock111RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock111RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock111RowsPart0 p hp

theorem case5SourceBlock111Keys :
    case5RangeCheck case5ActualBlockKeysOK 111 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock111.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock111 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock111KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock111KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock111KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock111KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock111KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock111KeysPart0 p hp


theorem case5SourceBlock112Enum :
    case5RangeCheck case5RowBlockCheck 112 1 = true :=
  case5BoundedRows_check 112 (by decide +kernel)

private theorem case5SourceBlock112RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry188.2)))) = true := by decide +kernel

theorem case5SourceBlock112RowsPart0Item0 : case5RowOk ((112,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock112KeysPart0Item0 : decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock112RowsPart0Item1 : case5RowOk ((112,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock112KeysPart0Item1 : decide (((112,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock112RowsPart0Item2 : case5RowOk ((112,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock112KeysPart0Item2 : decide (((112,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock112RowsPart0Item3 : case5RowOk ((112,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock112KeysPart0Item3 : decide (((112,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock112RowsPart0 : case5RowsForBlock112Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock112Part0, List.all_cons, List.all_nil, case5SourceBlock112RowsPart0Item0, case5SourceBlock112RowsPart0Item1, case5SourceBlock112RowsPart0Item2, case5SourceBlock112RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock112KeysPart0 :
    case5RowsForBlock112Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock112KeysPart0Item0 (case5BoolAndTrue case5SourceBlock112KeysPart0Item1 (case5BoolAndTrue case5SourceBlock112KeysPart0Item2 (case5BoolAndTrue case5SourceBlock112KeysPart0Item3 rfl))))

theorem case5SourceBlock112RowsPart1Item0 : case5RowOk ((112,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock112KeysPart1Item0 : decide (((112,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock112RowsPart1Item1 : case5RowOk ((112,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock112KeysPart1Item1 : decide (((112,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock112RowsPart1Item2 : case5RowOk ((112,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock112KeysPart1Item2 : decide (((112,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock112RowsPart1Item3 : case5RowOk ((112,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock112KeysPart1Item3 : decide (((112,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock112RowsPart1 : case5RowsForBlock112Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock112Part1, List.all_cons, List.all_nil, case5SourceBlock112RowsPart1Item0, case5SourceBlock112RowsPart1Item1, case5SourceBlock112RowsPart1Item2, case5SourceBlock112RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock112KeysPart1 :
    case5RowsForBlock112Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock112KeysPart1Item0 (case5BoolAndTrue case5SourceBlock112KeysPart1Item1 (case5BoolAndTrue case5SourceBlock112KeysPart1Item2 (case5BoolAndTrue case5SourceBlock112KeysPart1Item3 rfl))))

private theorem case5SourceBlock112RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry190.2)) && ((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry197.2))) && (((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 112) case5BEntry220.2)))) = true := by decide +kernel

theorem case5SourceBlock112RowsPart2Item0 : case5RowOk ((112,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock112KeysPart2Item0 : decide (((112,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock112RowsPart2Item1 : case5RowOk ((112,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock112KeysPart2Item1 : decide (((112,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock112RowsPart2Item2 : case5RowOk ((112,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock112KeysPart2Item2 : decide (((112,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock112RowsPart2Item3 : case5RowOk ((112,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock112KeysPart2Item3 : decide (((112,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock112RowsPart2 : case5RowsForBlock112Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock112Part2, List.all_cons, List.all_nil, case5SourceBlock112RowsPart2Item0, case5SourceBlock112RowsPart2Item1, case5SourceBlock112RowsPart2Item2, case5SourceBlock112RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock112KeysPart2 :
    case5RowsForBlock112Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock112KeysPart2Item0 (case5BoolAndTrue case5SourceBlock112KeysPart2Item1 (case5BoolAndTrue case5SourceBlock112KeysPart2Item2 (case5BoolAndTrue case5SourceBlock112KeysPart2Item3 rfl))))

theorem case5SourceBlock112RowsPart3Item0 : case5RowOk ((112,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock112KeysPart3Item0 : decide (((112,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock112RowsPart3Item1 : case5RowOk ((112,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock112KeysPart3Item1 : decide (((112,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock112RowsPart3Item2 : case5RowOk ((112,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock112KeysPart3Item2 : decide (((112,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock112RowsPart3Item3 : case5RowOk ((112,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((112,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock112RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock112KeysPart3Item3 : decide (((112,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((112,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock112RowsPart3 : case5RowsForBlock112Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock112Part3, List.all_cons, List.all_nil, case5SourceBlock112RowsPart3Item0, case5SourceBlock112RowsPart3Item1, case5SourceBlock112RowsPart3Item2, case5SourceBlock112RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock112KeysPart3 :
    case5RowsForBlock112Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((112,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((112,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock112KeysPart3Item0 (case5BoolAndTrue case5SourceBlock112KeysPart3Item1 (case5BoolAndTrue case5SourceBlock112KeysPart3Item2 (case5BoolAndTrue case5SourceBlock112KeysPart3Item3 rfl))))

theorem case5SourceBlock112Rows :
    case5RangeCheck case5ActualBlockRowsOK 112 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock112.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock112RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock112RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock112RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock112RowsPart0 p hp

theorem case5SourceBlock112Keys :
    case5RangeCheck case5ActualBlockKeysOK 112 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock112.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock112 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock112KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock112KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock112KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock112KeysPart0 p hp


theorem case5SourceBlock113Enum :
    case5RangeCheck case5RowBlockCheck 113 1 = true :=
  case5BoundedRows_check 113 (by decide +kernel)

private theorem case5SourceBlock113RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry176.2) && ((sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry177.2) && (sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry178.2))) && (((sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry179.2) && (sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 113) case5BEntry264.2)))) = true := by decide +kernel

theorem case5SourceBlock113RowsPart0Item0 : case5RowOk ((113,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).1).1)
theorem case5SourceBlock113KeysPart0Item0 : decide (((113,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock113RowsPart0Item1 : case5RowOk ((113,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock113KeysPart0Item1 : decide (((113,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock113RowsPart0Item2 : case5RowOk ((113,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock113KeysPart0Item2 : decide (((113,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock113RowsPart0Item3 : case5RowOk ((113,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock113KeysPart0Item3 : decide (((113,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock113RowsPart0 : case5RowsForBlock113Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock113Part0, List.all_cons, List.all_nil, case5SourceBlock113RowsPart0Item0, case5SourceBlock113RowsPart0Item1, case5SourceBlock113RowsPart0Item2, case5SourceBlock113RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock113KeysPart0 :
    case5RowsForBlock113Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((113,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((113,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((113,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock113KeysPart0Item0 (case5BoolAndTrue case5SourceBlock113KeysPart0Item1 (case5BoolAndTrue case5SourceBlock113KeysPart0Item2 (case5BoolAndTrue case5SourceBlock113KeysPart0Item3 rfl))))

theorem case5SourceBlock113RowsPart1Item0 : case5RowOk ((113,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock113KeysPart1Item0 : decide (((113,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock113RowsPart1Item1 : case5RowOk ((113,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock113KeysPart1Item1 : decide (((113,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock113RowsPart1Item2 : case5RowOk ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock113RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock113KeysPart1Item2 : decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((113,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock113RowsPart1 : case5RowsForBlock113Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock113Part1, List.all_cons, List.all_nil, case5SourceBlock113RowsPart1Item0, case5SourceBlock113RowsPart1Item1, case5SourceBlock113RowsPart1Item2, Bool.true_and]

theorem case5SourceBlock113KeysPart1 :
    case5RowsForBlock113Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((113,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((113,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((113,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock113KeysPart1Item0 (case5BoolAndTrue case5SourceBlock113KeysPart1Item1 (case5BoolAndTrue case5SourceBlock113KeysPart1Item2 rfl)))

theorem case5SourceBlock113Rows :
    case5RangeCheck case5ActualBlockRowsOK 113 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock113.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock113RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock113RowsPart0 p hp

theorem case5SourceBlock113Keys :
    case5RangeCheck case5ActualBlockKeysOK 113 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock113.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock113 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock113KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock113KeysPart0 p hp


theorem case5SourceBlock114Enum :
    case5RangeCheck case5RowBlockCheck 114 1 = true :=
  case5BoundedRows_check 114 (by decide +kernel)

private theorem case5SourceBlock114RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 114) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 114) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 114) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 114) case5BEntry265.2))) = true := by decide +kernel

theorem case5SourceBlock114RowsPart0Item0 : case5RowOk ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock114RowsPart0Item0_batch).1).1)
theorem case5SourceBlock114KeysPart0Item0 : decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock114RowsPart0Item1 : case5RowOk ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock114RowsPart0Item0_batch).1).2)
theorem case5SourceBlock114KeysPart0Item1 : decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock114RowsPart0Item2 : case5RowOk ((114,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((114,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock114RowsPart0Item0_batch).2).1)
theorem case5SourceBlock114KeysPart0Item2 : decide (((114,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((114,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock114RowsPart0Item3 : case5RowOk ((114,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((114,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock114RowsPart0Item0_batch).2).2)
theorem case5SourceBlock114KeysPart0Item3 : decide (((114,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((114,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock114RowsPart0 : case5RowsForBlock114Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock114Part0, List.all_cons, List.all_nil, case5SourceBlock114RowsPart0Item0, case5SourceBlock114RowsPart0Item1, case5SourceBlock114RowsPart0Item2, case5SourceBlock114RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock114KeysPart0 :
    case5RowsForBlock114Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((114,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((114,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock114KeysPart0Item0 (case5BoolAndTrue case5SourceBlock114KeysPart0Item1 (case5BoolAndTrue case5SourceBlock114KeysPart0Item2 (case5BoolAndTrue case5SourceBlock114KeysPart0Item3 rfl))))

theorem case5SourceBlock114Rows :
    case5RangeCheck case5ActualBlockRowsOK 114 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock114.all case5RowOk) = true
  exact case5SourceBlock114RowsPart0

theorem case5SourceBlock114Keys :
    case5RangeCheck case5ActualBlockKeysOK 114 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock114.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock114KeysPart0


theorem case5SourceBlock115Enum :
    case5RangeCheck case5RowBlockCheck 115 1 = true :=
  case5BoundedRows_check 115 (by decide +kernel)

private theorem case5SourceBlock115RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 115) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 115) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 115) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 115) case5BEntry269.2))) = true := by decide +kernel

theorem case5SourceBlock115RowsPart0Item0 : case5RowOk ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock115RowsPart0Item0_batch).1).1)
theorem case5SourceBlock115KeysPart0Item0 : decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((115,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock115RowsPart0Item1 : case5RowOk ((115,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((115,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock115RowsPart0Item0_batch).1).2)
theorem case5SourceBlock115KeysPart0Item1 : decide (((115,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((115,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock115RowsPart0Item2 : case5RowOk ((115,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((115,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock115RowsPart0Item0_batch).2).1)
theorem case5SourceBlock115KeysPart0Item2 : decide (((115,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((115,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock115RowsPart0Item3 : case5RowOk ((115,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((115,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock115RowsPart0Item0_batch).2).2)
theorem case5SourceBlock115KeysPart0Item3 : decide (((115,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((115,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock115RowsPart0 : case5RowsForBlock115Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock115Part0, List.all_cons, List.all_nil, case5SourceBlock115RowsPart0Item0, case5SourceBlock115RowsPart0Item1, case5SourceBlock115RowsPart0Item2, case5SourceBlock115RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock115KeysPart0 :
    case5RowsForBlock115Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((115,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((115,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((115,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((115,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock115KeysPart0Item0 (case5BoolAndTrue case5SourceBlock115KeysPart0Item1 (case5BoolAndTrue case5SourceBlock115KeysPart0Item2 (case5BoolAndTrue case5SourceBlock115KeysPart0Item3 rfl))))

theorem case5SourceBlock115Rows :
    case5RangeCheck case5ActualBlockRowsOK 115 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock115.all case5RowOk) = true
  exact case5SourceBlock115RowsPart0

theorem case5SourceBlock115Keys :
    case5RangeCheck case5ActualBlockKeysOK 115 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock115.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock115KeysPart0


theorem case5SourceBlock116Enum :
    case5RangeCheck case5RowBlockCheck 116 1 = true :=
  case5BoundedRows_check 116 (by decide +kernel)

private theorem case5SourceBlock116RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry264.2) && ((sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry266.2))) && ((sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry267.2) && ((sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 116) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock116RowsPart0Item0 : case5RowOk ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).1).1)
theorem case5SourceBlock116KeysPart0Item0 : decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock116RowsPart0Item1 : case5RowOk ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock116KeysPart0Item1 : decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock116RowsPart0Item2 : case5RowOk ((116,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock116KeysPart0Item2 : decide (((116,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock116RowsPart0Item3 : case5RowOk ((116,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).2).1)
theorem case5SourceBlock116KeysPart0Item3 : decide (((116,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock116RowsPart0 : case5RowsForBlock116Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock116Part0, List.all_cons, List.all_nil, case5SourceBlock116RowsPart0Item0, case5SourceBlock116RowsPart0Item1, case5SourceBlock116RowsPart0Item2, case5SourceBlock116RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock116KeysPart0 :
    case5RowsForBlock116Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((116,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock116KeysPart0Item0 (case5BoolAndTrue case5SourceBlock116KeysPart0Item1 (case5BoolAndTrue case5SourceBlock116KeysPart0Item2 (case5BoolAndTrue case5SourceBlock116KeysPart0Item3 rfl))))

theorem case5SourceBlock116RowsPart1Item0 : case5RowOk ((116,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock116KeysPart1Item0 : decide (((116,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock116RowsPart1Item1 : case5RowOk ((116,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((116,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock116RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock116KeysPart1Item1 : decide (((116,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((116,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock116RowsPart1 : case5RowsForBlock116Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock116Part1, List.all_cons, List.all_nil, case5SourceBlock116RowsPart1Item0, case5SourceBlock116RowsPart1Item1, Bool.true_and]

theorem case5SourceBlock116KeysPart1 :
    case5RowsForBlock116Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((116,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((116,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock116KeysPart1Item0 (case5BoolAndTrue case5SourceBlock116KeysPart1Item1 rfl))

theorem case5SourceBlock116Rows :
    case5RangeCheck case5ActualBlockRowsOK 116 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock116.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock116 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock116RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock116RowsPart0 p hp

theorem case5SourceBlock116Keys :
    case5RangeCheck case5ActualBlockKeysOK 116 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock116.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock116 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock116KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock116KeysPart0 p hp


theorem case5SourceBlock117Enum :
    case5RangeCheck case5RowBlockCheck 117 1 = true :=
  case5BoundedRows_check 117 (by decide +kernel)

private theorem case5SourceBlock117RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock117RowsPart0Item0 : case5RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock117KeysPart0Item0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock117RowsPart0Item1 : case5RowOk ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock117KeysPart0Item1 : decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock117RowsPart0Item2 : case5RowOk ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock117KeysPart0Item2 : decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock117RowsPart0Item3 : case5RowOk ((117,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock117KeysPart0Item3 : decide (((117,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock117RowsPart0 : case5RowsForBlock117Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock117Part0, List.all_cons, List.all_nil, case5SourceBlock117RowsPart0Item0, case5SourceBlock117RowsPart0Item1, case5SourceBlock117RowsPart0Item2, case5SourceBlock117RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock117KeysPart0 :
    case5RowsForBlock117Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock117KeysPart0Item0 (case5BoolAndTrue case5SourceBlock117KeysPart0Item1 (case5BoolAndTrue case5SourceBlock117KeysPart0Item2 (case5BoolAndTrue case5SourceBlock117KeysPart0Item3 rfl))))

theorem case5SourceBlock117RowsPart1Item0 : case5RowOk ((117,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock117KeysPart1Item0 : decide (((117,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock117RowsPart1Item1 : case5RowOk ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock117KeysPart1Item1 : decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock117RowsPart1Item2 : case5RowOk ((117,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock117KeysPart1Item2 : decide (((117,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock117RowsPart1Item3 : case5RowOk ((117,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock117RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock117KeysPart1Item3 : decide (((117,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock117RowsPart1 : case5RowsForBlock117Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock117Part1, List.all_cons, List.all_nil, case5SourceBlock117RowsPart1Item0, case5SourceBlock117RowsPart1Item1, case5SourceBlock117RowsPart1Item2, case5SourceBlock117RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock117KeysPart1 :
    case5RowsForBlock117Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((117,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock117KeysPart1Item0 (case5BoolAndTrue case5SourceBlock117KeysPart1Item1 (case5BoolAndTrue case5SourceBlock117KeysPart1Item2 (case5BoolAndTrue case5SourceBlock117KeysPart1Item3 rfl))))

private theorem case5SourceBlock117RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 117) case5BEntry288.2)) = true := by decide +kernel

theorem case5SourceBlock117RowsPart2Item0 : case5RowOk ((117,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock117RowsPart2Item0_batch).1)
theorem case5SourceBlock117KeysPart2Item0 : decide (((117,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock117RowsPart2Item1 : case5RowOk ((117,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((117,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock117RowsPart2Item0_batch).2)
theorem case5SourceBlock117KeysPart2Item1 : decide (((117,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((117,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock117RowsPart2 : case5RowsForBlock117Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock117Part2, List.all_cons, List.all_nil, case5SourceBlock117RowsPart2Item0, case5SourceBlock117RowsPart2Item1, Bool.true_and]

theorem case5SourceBlock117KeysPart2 :
    case5RowsForBlock117Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((117,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((117,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock117KeysPart2Item0 (case5BoolAndTrue case5SourceBlock117KeysPart2Item1 rfl))

theorem case5SourceBlock117Rows :
    case5RangeCheck case5ActualBlockRowsOK 117 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock117.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock117 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock117RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock117RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock117RowsPart0 p hp

theorem case5SourceBlock117Keys :
    case5RangeCheck case5ActualBlockKeysOK 117 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock117.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock117 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock117KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock117KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock117KeysPart0 p hp


theorem case5SourceBlock118Enum :
    case5RangeCheck case5RowBlockCheck 118 1 = true :=
  case5BoundedRows_check 118 (by decide +kernel)

private theorem case5SourceBlock118RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock118RowsPart0Item0 : case5RowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock118KeysPart0Item0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock118RowsPart0Item1 : case5RowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock118KeysPart0Item1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock118RowsPart0Item2 : case5RowOk ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock118KeysPart0Item2 : decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock118RowsPart0Item3 : case5RowOk ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock118KeysPart0Item3 : decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock118RowsPart0 : case5RowsForBlock118Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock118Part0, List.all_cons, List.all_nil, case5SourceBlock118RowsPart0Item0, case5SourceBlock118RowsPart0Item1, case5SourceBlock118RowsPart0Item2, case5SourceBlock118RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock118KeysPart0 :
    case5RowsForBlock118Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock118KeysPart0Item0 (case5BoolAndTrue case5SourceBlock118KeysPart0Item1 (case5BoolAndTrue case5SourceBlock118KeysPart0Item2 (case5BoolAndTrue case5SourceBlock118KeysPart0Item3 rfl))))

theorem case5SourceBlock118RowsPart1Item0 : case5RowOk ((118,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock118KeysPart1Item0 : decide (((118,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock118RowsPart1Item1 : case5RowOk ((118,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock118KeysPart1Item1 : decide (((118,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock118RowsPart1Item2 : case5RowOk ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock118KeysPart1Item2 : decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock118RowsPart1Item3 : case5RowOk ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock118KeysPart1Item3 : decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock118RowsPart1 : case5RowsForBlock118Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock118Part1, List.all_cons, List.all_nil, case5SourceBlock118RowsPart1Item0, case5SourceBlock118RowsPart1Item1, case5SourceBlock118RowsPart1Item2, case5SourceBlock118RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock118KeysPart1 :
    case5RowsForBlock118Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock118KeysPart1Item0 (case5BoolAndTrue case5SourceBlock118KeysPart1Item1 (case5BoolAndTrue case5SourceBlock118KeysPart1Item2 (case5BoolAndTrue case5SourceBlock118KeysPart1Item3 rfl))))

private theorem case5SourceBlock118RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry276.2))) && (((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry289.2)) && ((sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 118) case5BEntry299.2)))) = true := by decide +kernel

theorem case5SourceBlock118RowsPart2Item0 : case5RowOk ((118,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock118KeysPart2Item0 : decide (((118,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock118RowsPart2Item1 : case5RowOk ((118,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock118KeysPart2Item1 : decide (((118,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock118RowsPart2Item2 : case5RowOk ((118,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock118KeysPart2Item2 : decide (((118,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock118RowsPart2Item3 : case5RowOk ((118,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock118KeysPart2Item3 : decide (((118,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock118RowsPart2 : case5RowsForBlock118Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock118Part2, List.all_cons, List.all_nil, case5SourceBlock118RowsPart2Item0, case5SourceBlock118RowsPart2Item1, case5SourceBlock118RowsPart2Item2, case5SourceBlock118RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock118KeysPart2 :
    case5RowsForBlock118Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock118KeysPart2Item0 (case5BoolAndTrue case5SourceBlock118KeysPart2Item1 (case5BoolAndTrue case5SourceBlock118KeysPart2Item2 (case5BoolAndTrue case5SourceBlock118KeysPart2Item3 rfl))))

theorem case5SourceBlock118RowsPart3Item0 : case5RowOk ((118,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock118KeysPart3Item0 : decide (((118,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock118RowsPart3Item1 : case5RowOk ((118,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock118KeysPart3Item1 : decide (((118,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock118RowsPart3Item2 : case5RowOk ((118,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock118KeysPart3Item2 : decide (((118,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock118RowsPart3Item3 : case5RowOk ((118,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((118,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock118RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock118KeysPart3Item3 : decide (((118,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((118,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock118RowsPart3 : case5RowsForBlock118Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock118Part3, List.all_cons, List.all_nil, case5SourceBlock118RowsPart3Item0, case5SourceBlock118RowsPart3Item1, case5SourceBlock118RowsPart3Item2, case5SourceBlock118RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock118KeysPart3 :
    case5RowsForBlock118Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((118,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((118,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock118KeysPart3Item0 (case5BoolAndTrue case5SourceBlock118KeysPart3Item1 (case5BoolAndTrue case5SourceBlock118KeysPart3Item2 (case5BoolAndTrue case5SourceBlock118KeysPart3Item3 rfl))))

theorem case5SourceBlock118Rows :
    case5RangeCheck case5ActualBlockRowsOK 118 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock118.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock118RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock118RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock118RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock118RowsPart0 p hp

theorem case5SourceBlock118Keys :
    case5RangeCheck case5ActualBlockKeysOK 118 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock118.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock118 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock118KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock118KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock118KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock118KeysPart0 p hp


theorem case5SourceBlock119Enum :
    case5RangeCheck case5RowBlockCheck 119 1 = true :=
  case5BoundedRows_check 119 (by decide +kernel)

private theorem case5SourceBlock119RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry189.2)))) = true := by decide +kernel

theorem case5SourceBlock119RowsPart0Item0 : case5RowOk ((119,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock119KeysPart0Item0 : decide (((119,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock119RowsPart0Item1 : case5RowOk ((119,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock119KeysPart0Item1 : decide (((119,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock119RowsPart0Item2 : case5RowOk ((119,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock119KeysPart0Item2 : decide (((119,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock119RowsPart0Item3 : case5RowOk ((119,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock119KeysPart0Item3 : decide (((119,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock119RowsPart0 : case5RowsForBlock119Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock119Part0, List.all_cons, List.all_nil, case5SourceBlock119RowsPart0Item0, case5SourceBlock119RowsPart0Item1, case5SourceBlock119RowsPart0Item2, case5SourceBlock119RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock119KeysPart0 :
    case5RowsForBlock119Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock119KeysPart0Item0 (case5BoolAndTrue case5SourceBlock119KeysPart0Item1 (case5BoolAndTrue case5SourceBlock119KeysPart0Item2 (case5BoolAndTrue case5SourceBlock119KeysPart0Item3 rfl))))

theorem case5SourceBlock119RowsPart1Item0 : case5RowOk ((119,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock119KeysPart1Item0 : decide (((119,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock119RowsPart1Item1 : case5RowOk ((119,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock119KeysPart1Item1 : decide (((119,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock119RowsPart1Item2 : case5RowOk ((119,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock119KeysPart1Item2 : decide (((119,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock119RowsPart1Item3 : case5RowOk ((119,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock119KeysPart1Item3 : decide (((119,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock119RowsPart1 : case5RowsForBlock119Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock119Part1, List.all_cons, List.all_nil, case5SourceBlock119RowsPart1Item0, case5SourceBlock119RowsPart1Item1, case5SourceBlock119RowsPart1Item2, case5SourceBlock119RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock119KeysPart1 :
    case5RowsForBlock119Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock119KeysPart1Item0 (case5BoolAndTrue case5SourceBlock119KeysPart1Item1 (case5BoolAndTrue case5SourceBlock119KeysPart1Item2 (case5BoolAndTrue case5SourceBlock119KeysPart1Item3 rfl))))

private theorem case5SourceBlock119RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry196.2) && ((sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 119) case5BEntry213.2))) = true := by decide +kernel

theorem case5SourceBlock119RowsPart2Item0 : case5RowOk ((119,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock119RowsPart2Item0_batch).1)
theorem case5SourceBlock119KeysPart2Item0 : decide (((119,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock119RowsPart2Item1 : case5RowOk ((119,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart2Item0_batch).2).1)
theorem case5SourceBlock119KeysPart2Item1 : decide (((119,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock119RowsPart2Item2 : case5RowOk ((119,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((119,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock119RowsPart2Item0_batch).2).2)
theorem case5SourceBlock119KeysPart2Item2 : decide (((119,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((119,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock119RowsPart2 : case5RowsForBlock119Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock119Part2, List.all_cons, List.all_nil, case5SourceBlock119RowsPart2Item0, case5SourceBlock119RowsPart2Item1, case5SourceBlock119RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock119KeysPart2 :
    case5RowsForBlock119Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((119,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((119,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock119KeysPart2Item0 (case5BoolAndTrue case5SourceBlock119KeysPart2Item1 (case5BoolAndTrue case5SourceBlock119KeysPart2Item2 rfl)))

theorem case5SourceBlock119Rows :
    case5RangeCheck case5ActualBlockRowsOK 119 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock119.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock119RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock119RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock119RowsPart0 p hp

theorem case5SourceBlock119Keys :
    case5RangeCheck case5ActualBlockKeysOK 119 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock119.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock119 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock119KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock119KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock119KeysPart0 p hp


theorem case5SourceBlock120Enum :
    case5RangeCheck case5RowBlockCheck 120 1 = true :=
  case5BoundedRows_check 120 (by decide +kernel)

private theorem case5SourceBlock120RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 120) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 120) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 120) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 120) case5BEntry187.2))) = true := by decide +kernel

theorem case5SourceBlock120RowsPart0Item0 : case5RowOk ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock120RowsPart0Item0_batch).1).1)
theorem case5SourceBlock120KeysPart0Item0 : decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock120RowsPart0Item1 : case5RowOk ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock120RowsPart0Item0_batch).1).2)
theorem case5SourceBlock120KeysPart0Item1 : decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock120RowsPart0Item2 : case5RowOk ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock120RowsPart0Item0_batch).2).1)
theorem case5SourceBlock120KeysPart0Item2 : decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((120,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock120RowsPart0Item3 : case5RowOk ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock120RowsPart0Item0_batch).2).2)
theorem case5SourceBlock120KeysPart0Item3 : decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((120,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock120RowsPart0 : case5RowsForBlock120Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock120Part0, List.all_cons, List.all_nil, case5SourceBlock120RowsPart0Item0, case5SourceBlock120RowsPart0Item1, case5SourceBlock120RowsPart0Item2, case5SourceBlock120RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock120KeysPart0 :
    case5RowsForBlock120Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((120,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock120KeysPart0Item0 (case5BoolAndTrue case5SourceBlock120KeysPart0Item1 (case5BoolAndTrue case5SourceBlock120KeysPart0Item2 (case5BoolAndTrue case5SourceBlock120KeysPart0Item3 rfl))))

theorem case5SourceBlock120Rows :
    case5RangeCheck case5ActualBlockRowsOK 120 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock120.all case5RowOk) = true
  exact case5SourceBlock120RowsPart0

theorem case5SourceBlock120Keys :
    case5RangeCheck case5ActualBlockKeysOK 120 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock120.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock120KeysPart0


theorem case5SourceBlock121Enum :
    case5RangeCheck case5RowBlockCheck 121 1 = true :=
  case5BoundedRows_check 121 (by decide +kernel)

private theorem case5SourceBlock121RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 121) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 121) case5BEntry264.2)) = true := by decide +kernel

theorem case5SourceBlock121RowsPart0Item0 : case5RowOk ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock121RowsPart0Item0_batch).1)
theorem case5SourceBlock121KeysPart0Item0 : decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((121,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock121RowsPart0Item1 : case5RowOk ((121,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((121,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock121RowsPart0Item0_batch).2)
theorem case5SourceBlock121KeysPart0Item1 : decide (((121,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((121,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock121RowsPart0 : case5RowsForBlock121Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock121Part0, List.all_cons, List.all_nil, case5SourceBlock121RowsPart0Item0, case5SourceBlock121RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock121KeysPart0 :
    case5RowsForBlock121Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((121,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((121,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock121KeysPart0Item0 (case5BoolAndTrue case5SourceBlock121KeysPart0Item1 rfl))

theorem case5SourceBlock121Rows :
    case5RangeCheck case5ActualBlockRowsOK 121 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock121.all case5RowOk) = true
  exact case5SourceBlock121RowsPart0

theorem case5SourceBlock121Keys :
    case5RangeCheck case5ActualBlockKeysOK 121 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock121.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock121KeysPart0


theorem case5SourceBlock122Enum :
    case5RangeCheck case5RowBlockCheck 122 1 = true :=
  case5BoundedRows_check 122 (by decide +kernel)

private theorem case5SourceBlock122RowsPart0Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 122) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 122) case5BEntry265.2)) = true := by decide +kernel

theorem case5SourceBlock122RowsPart0Item0 : case5RowOk ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock122RowsPart0Item0_batch).1)
theorem case5SourceBlock122KeysPart0Item0 : decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((122,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock122RowsPart0Item1 : case5RowOk ((122,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((122,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock122RowsPart0Item0_batch).2)
theorem case5SourceBlock122KeysPart0Item1 : decide (((122,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((122,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock122RowsPart0 : case5RowsForBlock122Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock122Part0, List.all_cons, List.all_nil, case5SourceBlock122RowsPart0Item0, case5SourceBlock122RowsPart0Item1, Bool.true_and]

theorem case5SourceBlock122KeysPart0 :
    case5RowsForBlock122Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((122,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((122,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock122KeysPart0Item0 (case5BoolAndTrue case5SourceBlock122KeysPart0Item1 rfl))

theorem case5SourceBlock122Rows :
    case5RangeCheck case5ActualBlockRowsOK 122 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock122.all case5RowOk) = true
  exact case5SourceBlock122RowsPart0

theorem case5SourceBlock122Keys :
    case5RangeCheck case5ActualBlockKeysOK 122 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock122.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock122KeysPart0


theorem case5SourceBlock123Enum :
    case5RangeCheck case5RowBlockCheck 123 1 = true :=
  case5BoundedRows_check 123 (by decide +kernel)

private theorem case5SourceBlock123RowsPart0Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 123) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 123) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 123) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 123) case5BEntry269.2))) = true := by decide +kernel

theorem case5SourceBlock123RowsPart0Item0 : case5RowOk ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock123RowsPart0Item0_batch).1).1)
theorem case5SourceBlock123KeysPart0Item0 : decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((123,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock123RowsPart0Item1 : case5RowOk ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock123RowsPart0Item0_batch).1).2)
theorem case5SourceBlock123KeysPart0Item1 : decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((123,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock123RowsPart0Item2 : case5RowOk ((123,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((123,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock123RowsPart0Item0_batch).2).1)
theorem case5SourceBlock123KeysPart0Item2 : decide (((123,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((123,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock123RowsPart0Item3 : case5RowOk ((123,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((123,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock123RowsPart0Item0_batch).2).2)
theorem case5SourceBlock123KeysPart0Item3 : decide (((123,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((123,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock123RowsPart0 : case5RowsForBlock123Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock123Part0, List.all_cons, List.all_nil, case5SourceBlock123RowsPart0Item0, case5SourceBlock123RowsPart0Item1, case5SourceBlock123RowsPart0Item2, case5SourceBlock123RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock123KeysPart0 :
    case5RowsForBlock123Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((123,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((123,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((123,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((123,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock123KeysPart0Item0 (case5BoolAndTrue case5SourceBlock123KeysPart0Item1 (case5BoolAndTrue case5SourceBlock123KeysPart0Item2 (case5BoolAndTrue case5SourceBlock123KeysPart0Item3 rfl))))

theorem case5SourceBlock123Rows :
    case5RangeCheck case5ActualBlockRowsOK 123 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock123.all case5RowOk) = true
  exact case5SourceBlock123RowsPart0

theorem case5SourceBlock123Keys :
    case5RangeCheck case5ActualBlockKeysOK 123 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock123.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  exact case5SourceBlock123KeysPart0

end Conjectures.Erdos.P931.FourThree
