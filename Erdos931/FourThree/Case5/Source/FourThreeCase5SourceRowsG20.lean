module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock86Enum :
    case5RangeCheck case5RowBlockCheck 86 1 = true :=
  case5BoundedRows_check 86 (by decide +kernel)

private theorem case5SourceBlock86RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry188.2)))) = true := by decide +kernel

theorem case5SourceBlock86RowsPart0Item0 : case5RowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock86KeysPart0Item0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock86RowsPart0Item1 : case5RowOk ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock86KeysPart0Item1 : decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock86RowsPart0Item2 : case5RowOk ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock86KeysPart0Item2 : decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock86RowsPart0Item3 : case5RowOk ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock86KeysPart0Item3 : decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock86RowsPart0 : case5RowsForBlock86Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part0, List.all_cons, List.all_nil, case5SourceBlock86RowsPart0Item0, case5SourceBlock86RowsPart0Item1, case5SourceBlock86RowsPart0Item2, case5SourceBlock86RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart0 :
    case5RowsForBlock86Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart0Item0 (case5BoolAndTrue case5SourceBlock86KeysPart0Item1 (case5BoolAndTrue case5SourceBlock86KeysPart0Item2 (case5BoolAndTrue case5SourceBlock86KeysPart0Item3 rfl))))

theorem case5SourceBlock86RowsPart1Item0 : case5RowOk ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock86KeysPart1Item0 : decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock86RowsPart1Item1 : case5RowOk ((86,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock86KeysPart1Item1 : decide (((86,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock86RowsPart1Item2 : case5RowOk ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock86KeysPart1Item2 : decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock86RowsPart1Item3 : case5RowOk ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock86KeysPart1Item3 : decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock86RowsPart1 : case5RowsForBlock86Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part1, List.all_cons, List.all_nil, case5SourceBlock86RowsPart1Item0, case5SourceBlock86RowsPart1Item1, case5SourceBlock86RowsPart1Item2, case5SourceBlock86RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart1 :
    case5RowsForBlock86Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart1Item0 (case5BoolAndTrue case5SourceBlock86KeysPart1Item1 (case5BoolAndTrue case5SourceBlock86KeysPart1Item2 (case5BoolAndTrue case5SourceBlock86KeysPart1Item3 rfl))))

private theorem case5SourceBlock86RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry190.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry197.2))) && (((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry243.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry266.2)))) = true := by decide +kernel

theorem case5SourceBlock86RowsPart2Item0 : case5RowOk ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock86KeysPart2Item0 : decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock86RowsPart2Item1 : case5RowOk ((86,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock86KeysPart2Item1 : decide (((86,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock86RowsPart2Item2 : case5RowOk ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock86KeysPart2Item2 : decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock86RowsPart2Item3 : case5RowOk ((86,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock86KeysPart2Item3 : decide (((86,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock86RowsPart2 : case5RowsForBlock86Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part2, List.all_cons, List.all_nil, case5SourceBlock86RowsPart2Item0, case5SourceBlock86RowsPart2Item1, case5SourceBlock86RowsPart2Item2, case5SourceBlock86RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart2 :
    case5RowsForBlock86Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart2Item0 (case5BoolAndTrue case5SourceBlock86KeysPart2Item1 (case5BoolAndTrue case5SourceBlock86KeysPart2Item2 (case5BoolAndTrue case5SourceBlock86KeysPart2Item3 rfl))))

theorem case5SourceBlock86RowsPart3Item0 : case5RowOk ((86,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock86KeysPart3Item0 : decide (((86,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock86RowsPart3Item1 : case5RowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock86KeysPart3Item1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock86RowsPart3Item2 : case5RowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock86KeysPart3Item2 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock86RowsPart3Item3 : case5RowOk ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock86KeysPart3Item3 : decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock86RowsPart3 : case5RowsForBlock86Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part3, List.all_cons, List.all_nil, case5SourceBlock86RowsPart3Item0, case5SourceBlock86RowsPart3Item1, case5SourceBlock86RowsPart3Item2, case5SourceBlock86RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart3 :
    case5RowsForBlock86Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart3Item0 (case5BoolAndTrue case5SourceBlock86KeysPart3Item1 (case5BoolAndTrue case5SourceBlock86KeysPart3Item2 (case5BoolAndTrue case5SourceBlock86KeysPart3Item3 rfl))))

private theorem case5SourceBlock86RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry268.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry274.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry269.2))) && (((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry272.2)))) = true := by decide +kernel

theorem case5SourceBlock86RowsPart4Item0 : case5RowOk ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock86KeysPart4Item0 : decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock86RowsPart4Item1 : case5RowOk ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock86KeysPart4Item1 : decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock86RowsPart4Item2 : case5RowOk ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock86KeysPart4Item2 : decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock86RowsPart4Item3 : case5RowOk ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock86KeysPart4Item3 : decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock86RowsPart4 : case5RowsForBlock86Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part4, List.all_cons, List.all_nil, case5SourceBlock86RowsPart4Item0, case5SourceBlock86RowsPart4Item1, case5SourceBlock86RowsPart4Item2, case5SourceBlock86RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart4 :
    case5RowsForBlock86Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart4Item0 (case5BoolAndTrue case5SourceBlock86KeysPart4Item1 (case5BoolAndTrue case5SourceBlock86KeysPart4Item2 (case5BoolAndTrue case5SourceBlock86KeysPart4Item3 rfl))))

theorem case5SourceBlock86RowsPart5Item0 : case5RowOk ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock86KeysPart5Item0 : decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock86RowsPart5Item1 : case5RowOk ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock86KeysPart5Item1 : decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock86RowsPart5Item2 : case5RowOk ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock86KeysPart5Item2 : decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock86RowsPart5Item3 : case5RowOk ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock86RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock86KeysPart5Item3 : decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock86RowsPart5 : case5RowsForBlock86Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part5, List.all_cons, List.all_nil, case5SourceBlock86RowsPart5Item0, case5SourceBlock86RowsPart5Item1, case5SourceBlock86RowsPart5Item2, case5SourceBlock86RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock86KeysPart5 :
    case5RowsForBlock86Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart5Item0 (case5BoolAndTrue case5SourceBlock86KeysPart5Item1 (case5BoolAndTrue case5SourceBlock86KeysPart5Item2 (case5BoolAndTrue case5SourceBlock86KeysPart5Item3 rfl))))

private theorem case5SourceBlock86RowsPart6Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry276.2) && (sparseRow (case5LookupBlock case5BlockCache 86) case5BEntry273.2)) = true := by decide +kernel

theorem case5SourceBlock86RowsPart6Item0 : case5RowOk ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock86RowsPart6Item0_batch).1)
theorem case5SourceBlock86KeysPart6Item0 : decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock86RowsPart6Item1 : case5RowOk ((86,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((86,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock86RowsPart6Item0_batch).2)
theorem case5SourceBlock86KeysPart6Item1 : decide (((86,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((86,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock86RowsPart6 : case5RowsForBlock86Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock86Part6, List.all_cons, List.all_nil, case5SourceBlock86RowsPart6Item0, case5SourceBlock86RowsPart6Item1, Bool.true_and]

theorem case5SourceBlock86KeysPart6 :
    case5RowsForBlock86Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((86,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((86,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock86KeysPart6Item0 (case5BoolAndTrue case5SourceBlock86KeysPart6Item1 rfl))

theorem case5SourceBlock86Rows :
    case5RangeCheck case5ActualBlockRowsOK 86 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock86.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock86RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock86RowsPart0 p hp

theorem case5SourceBlock86Keys :
    case5RangeCheck case5ActualBlockKeysOK 86 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock86.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock86 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock86KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock86KeysPart0 p hp


theorem case5SourceBlock87Enum :
    case5RangeCheck case5RowBlockCheck 87 1 = true :=
  case5BoundedRows_check 87 (by decide +kernel)

private theorem case5SourceBlock87RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry188.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry265.2)))) = true := by decide +kernel

theorem case5SourceBlock87RowsPart0Item0 : case5RowOk ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock87KeysPart0Item0 : decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock87RowsPart0Item1 : case5RowOk ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock87KeysPart0Item1 : decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock87RowsPart0Item2 : case5RowOk ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock87KeysPart0Item2 : decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock87RowsPart0Item3 : case5RowOk ((87,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock87KeysPart0Item3 : decide (((87,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock87RowsPart0 : case5RowsForBlock87Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part0, List.all_cons, List.all_nil, case5SourceBlock87RowsPart0Item0, case5SourceBlock87RowsPart0Item1, case5SourceBlock87RowsPart0Item2, case5SourceBlock87RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart0 :
    case5RowsForBlock87Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart0Item0 (case5BoolAndTrue case5SourceBlock87KeysPart0Item1 (case5BoolAndTrue case5SourceBlock87KeysPart0Item2 (case5BoolAndTrue case5SourceBlock87KeysPart0Item3 rfl))))

theorem case5SourceBlock87RowsPart1Item0 : case5RowOk ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock87KeysPart1Item0 : decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock87RowsPart1Item1 : case5RowOk ((87,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock87KeysPart1Item1 : decide (((87,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock87RowsPart1Item2 : case5RowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock87KeysPart1Item2 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock87RowsPart1Item3 : case5RowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock87KeysPart1Item3 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock87RowsPart1 : case5RowsForBlock87Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part1, List.all_cons, List.all_nil, case5SourceBlock87RowsPart1Item0, case5SourceBlock87RowsPart1Item1, case5SourceBlock87RowsPart1Item2, case5SourceBlock87RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart1 :
    case5RowsForBlock87Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart1Item0 (case5BoolAndTrue case5SourceBlock87KeysPart1Item1 (case5BoolAndTrue case5SourceBlock87KeysPart1Item2 (case5BoolAndTrue case5SourceBlock87KeysPart1Item3 rfl))))

private theorem case5SourceBlock87RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry274.2))) && (((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry271.2)))) = true := by decide +kernel

theorem case5SourceBlock87RowsPart2Item0 : case5RowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock87KeysPart2Item0 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock87RowsPart2Item1 : case5RowOk ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock87KeysPart2Item1 : decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock87RowsPart2Item2 : case5RowOk ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock87KeysPart2Item2 : decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock87RowsPart2Item3 : case5RowOk ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock87KeysPart2Item3 : decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock87RowsPart2 : case5RowsForBlock87Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part2, List.all_cons, List.all_nil, case5SourceBlock87RowsPart2Item0, case5SourceBlock87RowsPart2Item1, case5SourceBlock87RowsPart2Item2, case5SourceBlock87RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart2 :
    case5RowsForBlock87Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart2Item0 (case5BoolAndTrue case5SourceBlock87KeysPart2Item1 (case5BoolAndTrue case5SourceBlock87KeysPart2Item2 (case5BoolAndTrue case5SourceBlock87KeysPart2Item3 rfl))))

theorem case5SourceBlock87RowsPart3Item0 : case5RowOk ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock87KeysPart3Item0 : decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock87RowsPart3Item1 : case5RowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock87KeysPart3Item1 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock87RowsPart3Item2 : case5RowOk ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock87KeysPart3Item2 : decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock87RowsPart3Item3 : case5RowOk ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock87KeysPart3Item3 : decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock87RowsPart3 : case5RowsForBlock87Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part3, List.all_cons, List.all_nil, case5SourceBlock87RowsPart3Item0, case5SourceBlock87RowsPart3Item1, case5SourceBlock87RowsPart3Item2, case5SourceBlock87RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart3 :
    case5RowsForBlock87Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart3Item0 (case5BoolAndTrue case5SourceBlock87KeysPart3Item1 (case5BoolAndTrue case5SourceBlock87KeysPart3Item2 (case5BoolAndTrue case5SourceBlock87KeysPart3Item3 rfl))))

private theorem case5SourceBlock87RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry279.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry276.2))) && (((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry281.2)) && ((sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry273.2)))) = true := by decide +kernel

theorem case5SourceBlock87RowsPart4Item0 : case5RowOk ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock87KeysPart4Item0 : decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock87RowsPart4Item1 : case5RowOk ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock87KeysPart4Item1 : decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock87RowsPart4Item2 : case5RowOk ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock87KeysPart4Item2 : decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock87RowsPart4Item3 : case5RowOk ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock87KeysPart4Item3 : decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock87RowsPart4 : case5RowsForBlock87Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part4, List.all_cons, List.all_nil, case5SourceBlock87RowsPart4Item0, case5SourceBlock87RowsPart4Item1, case5SourceBlock87RowsPart4Item2, case5SourceBlock87RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart4 :
    case5RowsForBlock87Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart4Item0 (case5BoolAndTrue case5SourceBlock87KeysPart4Item1 (case5BoolAndTrue case5SourceBlock87KeysPart4Item2 (case5BoolAndTrue case5SourceBlock87KeysPart4Item3 rfl))))

theorem case5SourceBlock87RowsPart5Item0 : case5RowOk ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock87KeysPart5Item0 : decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock87RowsPart5Item1 : case5RowOk ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock87KeysPart5Item1 : decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock87RowsPart5Item2 : case5RowOk ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock87KeysPart5Item2 : decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock87RowsPart5Item3 : case5RowOk ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock87RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock87KeysPart5Item3 : decide (((87,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock87RowsPart5 : case5RowsForBlock87Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part5, List.all_cons, List.all_nil, case5SourceBlock87RowsPart5Item0, case5SourceBlock87RowsPart5Item1, case5SourceBlock87RowsPart5Item2, case5SourceBlock87RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock87KeysPart5 :
    case5RowsForBlock87Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((87,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart5Item0 (case5BoolAndTrue case5SourceBlock87KeysPart5Item1 (case5BoolAndTrue case5SourceBlock87KeysPart5Item2 (case5BoolAndTrue case5SourceBlock87KeysPart5Item3 rfl))))

private theorem case5SourceBlock87RowsPart6Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 87) case5BEntry277.2) = true := by decide +kernel

theorem case5SourceBlock87RowsPart6Item0 : case5RowOk ((87,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((87,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero case5SourceBlock87RowsPart6Item0_batch)
theorem case5SourceBlock87KeysPart6Item0 : decide (((87,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((87,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock87RowsPart6 : case5RowsForBlock87Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock87Part6, List.all_cons, List.all_nil, case5SourceBlock87RowsPart6Item0, Bool.true_and]

theorem case5SourceBlock87KeysPart6 :
    case5RowsForBlock87Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((87,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock87KeysPart6Item0 rfl)

theorem case5SourceBlock87Rows :
    case5RangeCheck case5ActualBlockRowsOK 87 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock87.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock87RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock87RowsPart0 p hp

theorem case5SourceBlock87Keys :
    case5RangeCheck case5ActualBlockKeysOK 87 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock87.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock87 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock87KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock87KeysPart0 p hp


theorem case5SourceBlock88Enum :
    case5RangeCheck case5RowBlockCheck 88 1 = true :=
  case5BoundedRows_check 88 (by decide +kernel)

private theorem case5SourceBlock88RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry265.2))) && (((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry274.2)))) = true := by decide +kernel

theorem case5SourceBlock88RowsPart0Item0 : case5RowOk ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock88KeysPart0Item0 : decide (((88,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock88RowsPart0Item1 : case5RowOk ((88,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock88KeysPart0Item1 : decide (((88,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock88RowsPart0Item2 : case5RowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock88KeysPart0Item2 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock88RowsPart0Item3 : case5RowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock88KeysPart0Item3 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock88RowsPart0 : case5RowsForBlock88Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part0, List.all_cons, List.all_nil, case5SourceBlock88RowsPart0Item0, case5SourceBlock88RowsPart0Item1, case5SourceBlock88RowsPart0Item2, case5SourceBlock88RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart0 :
    case5RowsForBlock88Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart0Item0 (case5BoolAndTrue case5SourceBlock88KeysPart0Item1 (case5BoolAndTrue case5SourceBlock88KeysPart0Item2 (case5BoolAndTrue case5SourceBlock88KeysPart0Item3 rfl))))

theorem case5SourceBlock88RowsPart1Item0 : case5RowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock88KeysPart1Item0 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock88RowsPart1Item1 : case5RowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock88KeysPart1Item1 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock88RowsPart1Item2 : case5RowOk ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock88KeysPart1Item2 : decide (((88,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock88RowsPart1Item3 : case5RowOk ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock88KeysPart1Item3 : decide (((88,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock88RowsPart1 : case5RowsForBlock88Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part1, List.all_cons, List.all_nil, case5SourceBlock88RowsPart1Item0, case5SourceBlock88RowsPart1Item1, case5SourceBlock88RowsPart1Item2, case5SourceBlock88RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart1 :
    case5RowsForBlock88Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart1Item0 (case5BoolAndTrue case5SourceBlock88KeysPart1Item1 (case5BoolAndTrue case5SourceBlock88KeysPart1Item2 (case5BoolAndTrue case5SourceBlock88KeysPart1Item3 rfl))))

private theorem case5SourceBlock88RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry284.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry270.2))) && (((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry279.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry285.2)))) = true := by decide +kernel

theorem case5SourceBlock88RowsPart2Item0 : case5RowOk ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock88KeysPart2Item0 : decide (((88,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock88RowsPart2Item1 : case5RowOk ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock88KeysPart2Item1 : decide (((88,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry284 case5BEntryMem284 (by decide))

theorem case5SourceBlock88RowsPart2Item2 : case5RowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock88KeysPart2Item2 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock88RowsPart2Item3 : case5RowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock88KeysPart2Item3 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock88RowsPart2 : case5RowsForBlock88Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part2, List.all_cons, List.all_nil, case5SourceBlock88RowsPart2Item0, case5SourceBlock88RowsPart2Item1, case5SourceBlock88RowsPart2Item2, case5SourceBlock88RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart2 :
    case5RowsForBlock88Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart2Item0 (case5BoolAndTrue case5SourceBlock88KeysPart2Item1 (case5BoolAndTrue case5SourceBlock88KeysPart2Item2 (case5BoolAndTrue case5SourceBlock88KeysPart2Item3 rfl))))

theorem case5SourceBlock88RowsPart3Item0 : case5RowOk ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock88KeysPart3Item0 : decide (((88,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock88RowsPart3Item1 : case5RowOk ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock88KeysPart3Item1 : decide (((88,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock88RowsPart3Item2 : case5RowOk ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock88KeysPart3Item2 : decide (((88,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock88RowsPart3Item3 : case5RowOk ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock88KeysPart3Item3 : decide (((88,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry285 case5BEntryMem285 (by decide))

theorem case5SourceBlock88RowsPart3 : case5RowsForBlock88Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part3, List.all_cons, List.all_nil, case5SourceBlock88RowsPart3Item0, case5SourceBlock88RowsPart3Item1, case5SourceBlock88RowsPart3Item2, case5SourceBlock88RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart3 :
    case5RowsForBlock88Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart3Item0 (case5BoolAndTrue case5SourceBlock88KeysPart3Item1 (case5BoolAndTrue case5SourceBlock88KeysPart3Item2 (case5BoolAndTrue case5SourceBlock88KeysPart3Item3 rfl))))

private theorem case5SourceBlock88RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry286.2))) && (((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry281.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry287.2)) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry289.2)))) = true := by decide +kernel

theorem case5SourceBlock88RowsPart4Item0 : case5RowOk ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock88KeysPart4Item0 : decide (((88,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock88RowsPart4Item1 : case5RowOk ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock88KeysPart4Item1 : decide (((88,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock88RowsPart4Item2 : case5RowOk ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock88KeysPart4Item2 : decide (((88,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock88RowsPart4Item3 : case5RowOk ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock88KeysPart4Item3 : decide (((88,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry286 case5BEntryMem286 (by decide))

theorem case5SourceBlock88RowsPart4 : case5RowsForBlock88Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part4, List.all_cons, List.all_nil, case5SourceBlock88RowsPart4Item0, case5SourceBlock88RowsPart4Item1, case5SourceBlock88RowsPart4Item2, case5SourceBlock88RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart4 :
    case5RowsForBlock88Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart4Item0 (case5BoolAndTrue case5SourceBlock88KeysPart4Item1 (case5BoolAndTrue case5SourceBlock88KeysPart4Item2 (case5BoolAndTrue case5SourceBlock88KeysPart4Item3 rfl))))

theorem case5SourceBlock88RowsPart5Item0 : case5RowOk ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock88KeysPart5Item0 : decide (((88,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock88RowsPart5Item1 : case5RowOk ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock88KeysPart5Item1 : decide (((88,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry287 case5BEntryMem287 (by decide))

theorem case5SourceBlock88RowsPart5Item2 : case5RowOk ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock88KeysPart5Item2 : decide (((88,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock88RowsPart5Item3 : case5RowOk ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock88KeysPart5Item3 : decide (((88,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock88RowsPart5 : case5RowsForBlock88Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part5, List.all_cons, List.all_nil, case5SourceBlock88RowsPart5Item0, case5SourceBlock88RowsPart5Item1, case5SourceBlock88RowsPart5Item2, case5SourceBlock88RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart5 :
    case5RowsForBlock88Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart5Item0 (case5BoolAndTrue case5SourceBlock88KeysPart5Item1 (case5BoolAndTrue case5SourceBlock88KeysPart5Item2 (case5BoolAndTrue case5SourceBlock88KeysPart5Item3 rfl))))

private theorem case5SourceBlock88RowsPart6Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry297.2) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry299.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry273.2))) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry277.2) && ((sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry282.2) && (sparseRow (case5LookupBlock case5BlockCache 88) case5BEntry283.2)))) = true := by decide +kernel

theorem case5SourceBlock88RowsPart6Item0 : case5RowOk ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).1).1)
theorem case5SourceBlock88KeysPart6Item0 : decide (((88,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock88RowsPart6Item1 : case5RowOk ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock88KeysPart6Item1 : decide (((88,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock88RowsPart6Item2 : case5RowOk ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock88KeysPart6Item2 : decide (((88,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry273 case5BEntryMem273 (by decide))

theorem case5SourceBlock88RowsPart6Item3 : case5RowOk ((88,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).2).1)
theorem case5SourceBlock88KeysPart6Item3 : decide (((88,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry277 case5BEntryMem277 (by decide))

theorem case5SourceBlock88RowsPart6 : case5RowsForBlock88Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part6, List.all_cons, List.all_nil, case5SourceBlock88RowsPart6Item0, case5SourceBlock88RowsPart6Item1, case5SourceBlock88RowsPart6Item2, case5SourceBlock88RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock88KeysPart6 :
    case5RowsForBlock88Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart6Item0 (case5BoolAndTrue case5SourceBlock88KeysPart6Item1 (case5BoolAndTrue case5SourceBlock88KeysPart6Item2 (case5BoolAndTrue case5SourceBlock88KeysPart6Item3 rfl))))

theorem case5SourceBlock88RowsPart7Item0 : case5RowOk ((88,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock88KeysPart7Item0 : decide (((88,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry282 case5BEntryMem282 (by decide))

theorem case5SourceBlock88RowsPart7Item1 : case5RowOk ((88,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((88,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock88RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock88KeysPart7Item1 : decide (((88,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((88,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry283 case5BEntryMem283 (by decide))

theorem case5SourceBlock88RowsPart7 : case5RowsForBlock88Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock88Part7, List.all_cons, List.all_nil, case5SourceBlock88RowsPart7Item0, case5SourceBlock88RowsPart7Item1, Bool.true_and]

theorem case5SourceBlock88KeysPart7 :
    case5RowsForBlock88Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((88,⟨3,1,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((88,⟨3,1,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock88KeysPart7Item0 (case5BoolAndTrue case5SourceBlock88KeysPart7Item1 rfl))

theorem case5SourceBlock88Rows :
    case5RangeCheck case5ActualBlockRowsOK 88 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock88.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock88 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock88RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock88RowsPart0 p hp

theorem case5SourceBlock88Keys :
    case5RangeCheck case5ActualBlockKeysOK 88 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock88.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock88 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock88KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock88KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
