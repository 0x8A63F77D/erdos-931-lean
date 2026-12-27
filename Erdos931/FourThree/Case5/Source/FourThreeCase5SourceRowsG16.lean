module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock80Enum :
    case5RangeCheck case5RowBlockCheck 80 1 = true :=
  case5BoundedRows_check 80 (by decide +kernel)

private theorem case5SourceBlock80RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry189.2)))) = true := by decide +kernel

theorem case5SourceBlock80RowsPart0Item0 : case5RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock80KeysPart0Item0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock80RowsPart0Item1 : case5RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock80KeysPart0Item1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock80RowsPart0Item2 : case5RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock80KeysPart0Item2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock80RowsPart0Item3 : case5RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock80KeysPart0Item3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock80RowsPart0 : case5RowsForBlock80Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part0, List.all_cons, List.all_nil, case5SourceBlock80RowsPart0Item0, case5SourceBlock80RowsPart0Item1, case5SourceBlock80RowsPart0Item2, case5SourceBlock80RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart0 :
    case5RowsForBlock80Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart0Item0 (case5BoolAndTrue case5SourceBlock80KeysPart0Item1 (case5BoolAndTrue case5SourceBlock80KeysPart0Item2 (case5BoolAndTrue case5SourceBlock80KeysPart0Item3 rfl))))

theorem case5SourceBlock80RowsPart1Item0 : case5RowOk ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock80KeysPart1Item0 : decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock80RowsPart1Item1 : case5RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock80KeysPart1Item1 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock80RowsPart1Item2 : case5RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock80KeysPart1Item2 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock80RowsPart1Item3 : case5RowOk ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock80KeysPart1Item3 : decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock80RowsPart1 : case5RowsForBlock80Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part1, List.all_cons, List.all_nil, case5SourceBlock80RowsPart1Item0, case5SourceBlock80RowsPart1Item1, case5SourceBlock80RowsPart1Item2, case5SourceBlock80RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart1 :
    case5RowsForBlock80Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart1Item0 (case5BoolAndTrue case5SourceBlock80KeysPart1Item1 (case5BoolAndTrue case5SourceBlock80KeysPart1Item2 (case5BoolAndTrue case5SourceBlock80KeysPart1Item3 rfl))))

private theorem case5SourceBlock80RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry243.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry265.2))) && (((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry274.2)))) = true := by decide +kernel

theorem case5SourceBlock80RowsPart2Item0 : case5RowOk ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock80KeysPart2Item0 : decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock80RowsPart2Item1 : case5RowOk ((80,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock80KeysPart2Item1 : decide (((80,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock80RowsPart2Item2 : case5RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock80KeysPart2Item2 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock80RowsPart2Item3 : case5RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock80KeysPart2Item3 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock80RowsPart2 : case5RowsForBlock80Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part2, List.all_cons, List.all_nil, case5SourceBlock80RowsPart2Item0, case5SourceBlock80RowsPart2Item1, case5SourceBlock80RowsPart2Item2, case5SourceBlock80RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart2 :
    case5RowsForBlock80Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart2Item0 (case5BoolAndTrue case5SourceBlock80KeysPart2Item1 (case5BoolAndTrue case5SourceBlock80KeysPart2Item2 (case5BoolAndTrue case5SourceBlock80KeysPart2Item3 rfl))))

theorem case5SourceBlock80RowsPart3Item0 : case5RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock80KeysPart3Item0 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock80RowsPart3Item1 : case5RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock80KeysPart3Item1 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock80RowsPart3Item2 : case5RowOk ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock80KeysPart3Item2 : decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock80RowsPart3Item3 : case5RowOk ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock80KeysPart3Item3 : decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock80RowsPart3 : case5RowsForBlock80Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part3, List.all_cons, List.all_nil, case5SourceBlock80RowsPart3Item0, case5SourceBlock80RowsPart3Item1, case5SourceBlock80RowsPart3Item2, case5SourceBlock80RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart3 :
    case5RowsForBlock80Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart3Item0 (case5BoolAndTrue case5SourceBlock80KeysPart3Item1 (case5BoolAndTrue case5SourceBlock80KeysPart3Item2 (case5BoolAndTrue case5SourceBlock80KeysPart3Item3 rfl))))

private theorem case5SourceBlock80RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry284.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry270.2))) && (((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry285.2)))) = true := by decide +kernel

theorem case5SourceBlock80RowsPart4Item0 : case5RowOk ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock80KeysPart4Item0 : decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock80RowsPart4Item1 : case5RowOk ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock80KeysPart4Item1 : decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock80RowsPart4Item2 : case5RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock80KeysPart4Item2 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock80RowsPart4Item3 : case5RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock80KeysPart4Item3 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock80RowsPart4 : case5RowsForBlock80Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part4, List.all_cons, List.all_nil, case5SourceBlock80RowsPart4Item0, case5SourceBlock80RowsPart4Item1, case5SourceBlock80RowsPart4Item2, case5SourceBlock80RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart4 :
    case5RowsForBlock80Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart4Item0 (case5BoolAndTrue case5SourceBlock80KeysPart4Item1 (case5BoolAndTrue case5SourceBlock80KeysPart4Item2 (case5BoolAndTrue case5SourceBlock80KeysPart4Item3 rfl))))

theorem case5SourceBlock80RowsPart5Item0 : case5RowOk ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock80KeysPart5Item0 : decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock80RowsPart5Item1 : case5RowOk ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock80KeysPart5Item1 : decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock80RowsPart5Item2 : case5RowOk ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock80KeysPart5Item2 : decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock80RowsPart5Item3 : case5RowOk ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock80KeysPart5Item3 : decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock80RowsPart5 : case5RowsForBlock80Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part5, List.all_cons, List.all_nil, case5SourceBlock80RowsPart5Item0, case5SourceBlock80RowsPart5Item1, case5SourceBlock80RowsPart5Item2, case5SourceBlock80RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart5 :
    case5RowsForBlock80Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart5Item0 (case5BoolAndTrue case5SourceBlock80KeysPart5Item1 (case5BoolAndTrue case5SourceBlock80KeysPart5Item2 (case5BoolAndTrue case5SourceBlock80KeysPart5Item3 rfl))))

private theorem case5SourceBlock80RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry286.2))) && (((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry287.2)) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry289.2)))) = true := by decide +kernel

theorem case5SourceBlock80RowsPart6Item0 : case5RowOk ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock80KeysPart6Item0 : decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock80RowsPart6Item1 : case5RowOk ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock80KeysPart6Item1 : decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock80RowsPart6Item2 : case5RowOk ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock80KeysPart6Item2 : decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock80RowsPart6Item3 : case5RowOk ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock80KeysPart6Item3 : decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock80RowsPart6 : case5RowsForBlock80Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part6, List.all_cons, List.all_nil, case5SourceBlock80RowsPart6Item0, case5SourceBlock80RowsPart6Item1, case5SourceBlock80RowsPart6Item2, case5SourceBlock80RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart6 :
    case5RowsForBlock80Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart6Item0 (case5BoolAndTrue case5SourceBlock80KeysPart6Item1 (case5BoolAndTrue case5SourceBlock80KeysPart6Item2 (case5BoolAndTrue case5SourceBlock80KeysPart6Item3 rfl))))

theorem case5SourceBlock80RowsPart7Item0 : case5RowOk ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock80KeysPart7Item0 : decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock80RowsPart7Item1 : case5RowOk ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock80KeysPart7Item1 : decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock80RowsPart7Item2 : case5RowOk ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock80KeysPart7Item2 : decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock80RowsPart7Item3 : case5RowOk ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock80KeysPart7Item3 : decide (((80,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock80RowsPart7 : case5RowsForBlock80Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part7, List.all_cons, List.all_nil, case5SourceBlock80RowsPart7Item0, case5SourceBlock80RowsPart7Item1, case5SourceBlock80RowsPart7Item2, case5SourceBlock80RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart7 :
    case5RowsForBlock80Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart7Item0 (case5BoolAndTrue case5SourceBlock80KeysPart7Item1 (case5BoolAndTrue case5SourceBlock80KeysPart7Item2 (case5BoolAndTrue case5SourceBlock80KeysPart7Item3 rfl))))

private theorem case5SourceBlock80RowsPart8Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry273.2) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry282.2))) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry290.2) && ((sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry283.2) && (sparseRow (case5LookupBlock case5BlockCache 80) case5BEntry291.2)))) = true := by decide +kernel

theorem case5SourceBlock80RowsPart8Item0 : case5RowOk ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).1).1)
theorem case5SourceBlock80KeysPart8Item0 : decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock80RowsPart8Item1 : case5RowOk ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock80KeysPart8Item1 : decide (((80,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock80RowsPart8Item2 : case5RowOk ((80,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock80KeysPart8Item2 : decide (((80,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock80RowsPart8Item3 : case5RowOk ((80,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).2).1)
theorem case5SourceBlock80KeysPart8Item3 : decide (((80,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock80RowsPart8 : case5RowsForBlock80Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part8, List.all_cons, List.all_nil, case5SourceBlock80RowsPart8Item0, case5SourceBlock80RowsPart8Item1, case5SourceBlock80RowsPart8Item2, case5SourceBlock80RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock80KeysPart8 :
    case5RowsForBlock80Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart8Item0 (case5BoolAndTrue case5SourceBlock80KeysPart8Item1 (case5BoolAndTrue case5SourceBlock80KeysPart8Item2 (case5BoolAndTrue case5SourceBlock80KeysPart8Item3 rfl))))

theorem case5SourceBlock80RowsPart9Item0 : case5RowOk ((80,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock80KeysPart9Item0 : decide (((80,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock80RowsPart9Item1 : case5RowOk ((80,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((80,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock80RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock80KeysPart9Item1 : decide (((80,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((80,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock80RowsPart9 : case5RowsForBlock80Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock80Part9, List.all_cons, List.all_nil, case5SourceBlock80RowsPart9Item0, case5SourceBlock80RowsPart9Item1, Bool.true_and]

theorem case5SourceBlock80KeysPart9 :
    case5RowsForBlock80Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((80,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((80,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock80KeysPart9Item0 (case5BoolAndTrue case5SourceBlock80KeysPart9Item1 rfl))

theorem case5SourceBlock80Rows :
    case5RangeCheck case5ActualBlockRowsOK 80 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock80.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock80RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock80RowsPart0 p hp

theorem case5SourceBlock80Keys :
    case5RangeCheck case5ActualBlockKeysOK 80 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock80.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock80 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock80KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock80KeysPart0 p hp


theorem case5SourceBlock81Enum :
    case5RangeCheck case5RowBlockCheck 81 1 = true :=
  case5BoundedRows_check 81 (by decide +kernel)

private theorem case5SourceBlock81RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry187.2))) && (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry267.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart0Item0 : case5RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock81KeysPart0Item0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock81RowsPart0Item1 : case5RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock81KeysPart0Item1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock81RowsPart0Item2 : case5RowOk ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock81KeysPart0Item2 : decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock81RowsPart0Item3 : case5RowOk ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock81KeysPart0Item3 : decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock81RowsPart0 : case5RowsForBlock81Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part0, List.all_cons, List.all_nil, case5SourceBlock81RowsPart0Item0, case5SourceBlock81RowsPart0Item1, case5SourceBlock81RowsPart0Item2, case5SourceBlock81RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart0 :
    case5RowsForBlock81Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart0Item0 (case5BoolAndTrue case5SourceBlock81KeysPart0Item1 (case5BoolAndTrue case5SourceBlock81KeysPart0Item2 (case5BoolAndTrue case5SourceBlock81KeysPart0Item3 rfl))))

theorem case5SourceBlock81RowsPart1Item0 : case5RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock81KeysPart1Item0 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock81RowsPart1Item1 : case5RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock81KeysPart1Item1 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock81RowsPart1Item2 : case5RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart1Item2 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock81RowsPart1Item3 : case5RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart1Item3 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock81RowsPart1 : case5RowsForBlock81Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part1, List.all_cons, List.all_nil, case5SourceBlock81RowsPart1Item0, case5SourceBlock81RowsPart1Item1, case5SourceBlock81RowsPart1Item2, case5SourceBlock81RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart1 :
    case5RowsForBlock81Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart1Item0 (case5BoolAndTrue case5SourceBlock81KeysPart1Item1 (case5BoolAndTrue case5SourceBlock81KeysPart1Item2 (case5BoolAndTrue case5SourceBlock81KeysPart1Item3 rfl))))

private theorem case5SourceBlock81RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry284.2))) && (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry292.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart2Item0 : case5RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock81KeysPart2Item0 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock81RowsPart2Item1 : case5RowOk ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock81KeysPart2Item1 : decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock81RowsPart2Item2 : case5RowOk ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock81KeysPart2Item2 : decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock81RowsPart2Item3 : case5RowOk ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock81KeysPart2Item3 : decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock81RowsPart2 : case5RowsForBlock81Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part2, List.all_cons, List.all_nil, case5SourceBlock81RowsPart2Item0, case5SourceBlock81RowsPart2Item1, case5SourceBlock81RowsPart2Item2, case5SourceBlock81RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart2 :
    case5RowsForBlock81Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart2Item0 (case5BoolAndTrue case5SourceBlock81KeysPart2Item1 (case5BoolAndTrue case5SourceBlock81KeysPart2Item2 (case5BoolAndTrue case5SourceBlock81KeysPart2Item3 rfl))))

theorem case5SourceBlock81RowsPart3Item0 : case5RowOk ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock81KeysPart3Item0 : decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry292 case5BEntryMem292 (by decide))

theorem case5SourceBlock81RowsPart3Item1 : case5RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock81KeysPart3Item1 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock81RowsPart3Item2 : case5RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart3Item2 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock81RowsPart3Item3 : case5RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart3Item3 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock81RowsPart3 : case5RowsForBlock81Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part3, List.all_cons, List.all_nil, case5SourceBlock81RowsPart3Item0, case5SourceBlock81RowsPart3Item1, case5SourceBlock81RowsPart3Item2, case5SourceBlock81RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart3 :
    case5RowsForBlock81Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart3Item0 (case5BoolAndTrue case5SourceBlock81KeysPart3Item1 (case5BoolAndTrue case5SourceBlock81KeysPart3Item2 (case5BoolAndTrue case5SourceBlock81KeysPart3Item3 rfl))))

private theorem case5SourceBlock81RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry279.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry285.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry293.2))) && (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry286.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart4Item0 : case5RowOk ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock81KeysPart4Item0 : decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock81RowsPart4Item1 : case5RowOk ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock81KeysPart4Item1 : decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock81RowsPart4Item2 : case5RowOk ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock81KeysPart4Item2 : decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock81RowsPart4Item3 : case5RowOk ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock81KeysPart4Item3 : decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry293 case5BEntryMem293 (by decide))

theorem case5SourceBlock81RowsPart4 : case5RowsForBlock81Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part4, List.all_cons, List.all_nil, case5SourceBlock81RowsPart4Item0, case5SourceBlock81RowsPart4Item1, case5SourceBlock81RowsPart4Item2, case5SourceBlock81RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart4 :
    case5RowsForBlock81Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart4Item0 (case5BoolAndTrue case5SourceBlock81KeysPart4Item1 (case5BoolAndTrue case5SourceBlock81KeysPart4Item2 (case5BoolAndTrue case5SourceBlock81KeysPart4Item3 rfl))))

theorem case5SourceBlock81RowsPart5Item0 : case5RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock81KeysPart5Item0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock81RowsPart5Item1 : case5RowOk ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock81KeysPart5Item1 : decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock81RowsPart5Item2 : case5RowOk ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart5Item2 : decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock81RowsPart5Item3 : case5RowOk ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart5Item3 : decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock81RowsPart5 : case5RowsForBlock81Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part5, List.all_cons, List.all_nil, case5SourceBlock81RowsPart5Item0, case5SourceBlock81RowsPart5Item1, case5SourceBlock81RowsPart5Item2, case5SourceBlock81RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart5 :
    case5RowsForBlock81Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart5Item0 (case5BoolAndTrue case5SourceBlock81KeysPart5Item1 (case5BoolAndTrue case5SourceBlock81KeysPart5Item2 (case5BoolAndTrue case5SourceBlock81KeysPart5Item3 rfl))))

private theorem case5SourceBlock81RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry294.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry281.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry287.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry295.2))) && (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry296.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry288.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry289.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry297.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart6Item0 : case5RowOk ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock81KeysPart6Item0 : decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry294 case5BEntryMem294 (by decide))

theorem case5SourceBlock81RowsPart6Item1 : case5RowOk ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock81KeysPart6Item1 : decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock81RowsPart6Item2 : case5RowOk ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock81KeysPart6Item2 : decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock81RowsPart6Item3 : case5RowOk ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock81KeysPart6Item3 : decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry295 case5BEntryMem295 (by decide))

theorem case5SourceBlock81RowsPart6 : case5RowsForBlock81Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part6, List.all_cons, List.all_nil, case5SourceBlock81RowsPart6Item0, case5SourceBlock81RowsPart6Item1, case5SourceBlock81RowsPart6Item2, case5SourceBlock81RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart6 :
    case5RowsForBlock81Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart6Item0 (case5BoolAndTrue case5SourceBlock81KeysPart6Item1 (case5BoolAndTrue case5SourceBlock81KeysPart6Item2 (case5BoolAndTrue case5SourceBlock81KeysPart6Item3 rfl))))

theorem case5SourceBlock81RowsPart7Item0 : case5RowOk ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock81KeysPart7Item0 : decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry296 case5BEntryMem296 (by decide))

theorem case5SourceBlock81RowsPart7Item1 : case5RowOk ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock81KeysPart7Item1 : decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock81RowsPart7Item2 : case5RowOk ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart7Item2 : decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock81RowsPart7Item3 : case5RowOk ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart7Item3 : decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock81RowsPart7 : case5RowsForBlock81Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part7, List.all_cons, List.all_nil, case5SourceBlock81RowsPart7Item0, case5SourceBlock81RowsPart7Item1, case5SourceBlock81RowsPart7Item2, case5SourceBlock81RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart7 :
    case5RowsForBlock81Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart7Item0 (case5BoolAndTrue case5SourceBlock81KeysPart7Item1 (case5BoolAndTrue case5SourceBlock81KeysPart7Item2 (case5BoolAndTrue case5SourceBlock81KeysPart7Item3 rfl))))

private theorem case5SourceBlock81RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry298.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry299.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry300.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry273.2))) && (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry277.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry282.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry290.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry301.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart8Item0 : case5RowOk ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock81KeysPart8Item0 : decide (((81,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry298 case5BEntryMem298 (by decide))

theorem case5SourceBlock81RowsPart8Item1 : case5RowOk ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock81KeysPart8Item1 : decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock81RowsPart8Item2 : case5RowOk ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock81KeysPart8Item2 : decide (((81,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry300 case5BEntryMem300 (by decide))

theorem case5SourceBlock81RowsPart8Item3 : case5RowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock81KeysPart8Item3 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock81RowsPart8 : case5RowsForBlock81Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part8, List.all_cons, List.all_nil, case5SourceBlock81RowsPart8Item0, case5SourceBlock81RowsPart8Item1, case5SourceBlock81RowsPart8Item2, case5SourceBlock81RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart8 :
    case5RowsForBlock81Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart8Item0 (case5BoolAndTrue case5SourceBlock81KeysPart8Item1 (case5BoolAndTrue case5SourceBlock81KeysPart8Item2 (case5BoolAndTrue case5SourceBlock81KeysPart8Item3 rfl))))

theorem case5SourceBlock81RowsPart9Item0 : case5RowOk ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock81KeysPart9Item0 : decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock81RowsPart9Item1 : case5RowOk ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock81KeysPart9Item1 : decide (((81,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock81RowsPart9Item2 : case5RowOk ((81,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart9Item2 : decide (((81,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry290 case5BEntryMem290 (by decide))

theorem case5SourceBlock81RowsPart9Item3 : case5RowOk ((81,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart9Item3 : decide (((81,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry301 case5BEntryMem301 (by decide))

theorem case5SourceBlock81RowsPart9 : case5RowsForBlock81Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part9, List.all_cons, List.all_nil, case5SourceBlock81RowsPart9Item0, case5SourceBlock81RowsPart9Item1, case5SourceBlock81RowsPart9Item2, case5SourceBlock81RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart9 :
    case5RowsForBlock81Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart9Item0 (case5BoolAndTrue case5SourceBlock81KeysPart9Item1 (case5BoolAndTrue case5SourceBlock81KeysPart9Item2 (case5BoolAndTrue case5SourceBlock81KeysPart9Item3 rfl))))

private theorem case5SourceBlock81RowsPart10Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry283.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry291.2)) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry302.2) && ((sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry303.2) && (sparseRow (case5LookupBlock case5BlockCache 81) case5BEntry304.2)))) = true := by decide +kernel

theorem case5SourceBlock81RowsPart10Item0 : case5RowOk ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart10Item0_batch).1).1)
theorem case5SourceBlock81KeysPart10Item0 : decide (((81,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock81RowsPart10Item1 : case5RowOk ((81,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart10Item0_batch).1).2)
theorem case5SourceBlock81KeysPart10Item1 : decide (((81,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry291 case5BEntryMem291 (by decide))

theorem case5SourceBlock81RowsPart10Item2 : case5RowOk ((81,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart10Item0_batch).2).1)
theorem case5SourceBlock81KeysPart10Item2 : decide (((81,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry302 case5BEntryMem302 (by decide))

theorem case5SourceBlock81RowsPart10Item3 : case5RowOk ((81,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock81KeysPart10Item3 : decide (((81,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry303 case5BEntryMem303 (by decide))

theorem case5SourceBlock81RowsPart10 : case5RowsForBlock81Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part10, List.all_cons, List.all_nil, case5SourceBlock81RowsPart10Item0, case5SourceBlock81RowsPart10Item1, case5SourceBlock81RowsPart10Item2, case5SourceBlock81RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock81KeysPart10 :
    case5RowsForBlock81Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((81,⟨3,1,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart10Item0 (case5BoolAndTrue case5SourceBlock81KeysPart10Item1 (case5BoolAndTrue case5SourceBlock81KeysPart10Item2 (case5BoolAndTrue case5SourceBlock81KeysPart10Item3 rfl))))

theorem case5SourceBlock81RowsPart11Item0 : case5RowOk ((81,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((81,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock81RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock81KeysPart11Item0 : decide (((81,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((81,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry304 case5BEntryMem304 (by decide))

theorem case5SourceBlock81RowsPart11 : case5RowsForBlock81Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock81Part11, List.all_cons, List.all_nil, case5SourceBlock81RowsPart11Item0, Bool.true_and]

theorem case5SourceBlock81KeysPart11 :
    case5RowsForBlock81Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((81,⟨3,1,3,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock81KeysPart11Item0 rfl)

theorem case5SourceBlock81Rows :
    case5RangeCheck case5ActualBlockRowsOK 81 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock81.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock81RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock81RowsPart0 p hp

theorem case5SourceBlock81Keys :
    case5RangeCheck case5ActualBlockKeysOK 81 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock81.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock81 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock81KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock81KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
