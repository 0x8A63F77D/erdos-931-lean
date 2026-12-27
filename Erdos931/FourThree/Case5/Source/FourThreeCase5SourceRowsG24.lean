module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock98Enum :
    case5RangeCheck case5RowBlockCheck 98 1 = true :=
  case5BoundedRows_check 98 (by decide +kernel)

private theorem case5SourceBlock98RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock98RowsPart0Item0 : case5RowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock98KeysPart0Item0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock98RowsPart0Item1 : case5RowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock98KeysPart0Item1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock98RowsPart0Item2 : case5RowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock98KeysPart0Item2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock98RowsPart0Item3 : case5RowOk ((98,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock98KeysPart0Item3 : decide (((98,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock98RowsPart0 : case5RowsForBlock98Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part0, List.all_cons, List.all_nil, case5SourceBlock98RowsPart0Item0, case5SourceBlock98RowsPart0Item1, case5SourceBlock98RowsPart0Item2, case5SourceBlock98RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart0 :
    case5RowsForBlock98Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart0Item0 (case5BoolAndTrue case5SourceBlock98KeysPart0Item1 (case5BoolAndTrue case5SourceBlock98KeysPart0Item2 (case5BoolAndTrue case5SourceBlock98KeysPart0Item3 rfl))))

theorem case5SourceBlock98RowsPart1Item0 : case5RowOk ((98,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock98KeysPart1Item0 : decide (((98,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock98RowsPart1Item1 : case5RowOk ((98,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock98KeysPart1Item1 : decide (((98,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock98RowsPart1Item2 : case5RowOk ((98,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock98KeysPart1Item2 : decide (((98,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock98RowsPart1Item3 : case5RowOk ((98,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock98KeysPart1Item3 : decide (((98,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock98RowsPart1 : case5RowsForBlock98Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part1, List.all_cons, List.all_nil, case5SourceBlock98RowsPart1Item0, case5SourceBlock98RowsPart1Item1, case5SourceBlock98RowsPart1Item2, case5SourceBlock98RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart1 :
    case5RowsForBlock98Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart1Item0 (case5BoolAndTrue case5SourceBlock98KeysPart1Item1 (case5BoolAndTrue case5SourceBlock98KeysPart1Item2 (case5BoolAndTrue case5SourceBlock98KeysPart1Item3 rfl))))

private theorem case5SourceBlock98RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry188.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry190.2))) && (((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry191.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry192.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry197.2)))) = true := by decide +kernel

theorem case5SourceBlock98RowsPart2Item0 : case5RowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock98KeysPart2Item0 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock98RowsPart2Item1 : case5RowOk ((98,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock98KeysPart2Item1 : decide (((98,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock98RowsPart2Item2 : case5RowOk ((98,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock98KeysPart2Item2 : decide (((98,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock98RowsPart2Item3 : case5RowOk ((98,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock98KeysPart2Item3 : decide (((98,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock98RowsPart2 : case5RowsForBlock98Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part2, List.all_cons, List.all_nil, case5SourceBlock98RowsPart2Item0, case5SourceBlock98RowsPart2Item1, case5SourceBlock98RowsPart2Item2, case5SourceBlock98RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart2 :
    case5RowsForBlock98Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart2Item0 (case5BoolAndTrue case5SourceBlock98KeysPart2Item1 (case5BoolAndTrue case5SourceBlock98KeysPart2Item2 (case5BoolAndTrue case5SourceBlock98KeysPart2Item3 rfl))))

theorem case5SourceBlock98RowsPart3Item0 : case5RowOk ((98,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock98KeysPart3Item0 : decide (((98,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock98RowsPart3Item1 : case5RowOk ((98,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock98KeysPart3Item1 : decide (((98,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock98RowsPart3Item2 : case5RowOk ((98,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock98KeysPart3Item2 : decide (((98,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock98RowsPart3Item3 : case5RowOk ((98,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock98KeysPart3Item3 : decide (((98,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock98RowsPart3 : case5RowsForBlock98Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part3, List.all_cons, List.all_nil, case5SourceBlock98RowsPart3Item0, case5SourceBlock98RowsPart3Item1, case5SourceBlock98RowsPart3Item2, case5SourceBlock98RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart3 :
    case5RowsForBlock98Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart3Item0 (case5BoolAndTrue case5SourceBlock98KeysPart3Item1 (case5BoolAndTrue case5SourceBlock98KeysPart3Item2 (case5BoolAndTrue case5SourceBlock98KeysPart3Item3 rfl))))

private theorem case5SourceBlock98RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry199.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry203.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry204.2))) && (((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry215.2)))) = true := by decide +kernel

theorem case5SourceBlock98RowsPart4Item0 : case5RowOk ((98,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock98KeysPart4Item0 : decide (((98,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock98RowsPart4Item1 : case5RowOk ((98,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock98KeysPart4Item1 : decide (((98,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock98RowsPart4Item2 : case5RowOk ((98,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock98KeysPart4Item2 : decide (((98,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock98RowsPart4Item3 : case5RowOk ((98,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock98KeysPart4Item3 : decide (((98,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock98RowsPart4 : case5RowsForBlock98Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part4, List.all_cons, List.all_nil, case5SourceBlock98RowsPart4Item0, case5SourceBlock98RowsPart4Item1, case5SourceBlock98RowsPart4Item2, case5SourceBlock98RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart4 :
    case5RowsForBlock98Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart4Item0 (case5BoolAndTrue case5SourceBlock98KeysPart4Item1 (case5BoolAndTrue case5SourceBlock98KeysPart4Item2 (case5BoolAndTrue case5SourceBlock98KeysPart4Item3 rfl))))

theorem case5SourceBlock98RowsPart5Item0 : case5RowOk ((98,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock98KeysPart5Item0 : decide (((98,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock98RowsPart5Item1 : case5RowOk ((98,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock98KeysPart5Item1 : decide (((98,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock98RowsPart5Item2 : case5RowOk ((98,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock98KeysPart5Item2 : decide (((98,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock98RowsPart5Item3 : case5RowOk ((98,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock98KeysPart5Item3 : decide (((98,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock98RowsPart5 : case5RowsForBlock98Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part5, List.all_cons, List.all_nil, case5SourceBlock98RowsPart5Item0, case5SourceBlock98RowsPart5Item1, case5SourceBlock98RowsPart5Item2, case5SourceBlock98RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart5 :
    case5RowsForBlock98Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart5Item0 (case5BoolAndTrue case5SourceBlock98KeysPart5Item1 (case5BoolAndTrue case5SourceBlock98KeysPart5Item2 (case5BoolAndTrue case5SourceBlock98KeysPart5Item3 rfl))))

private theorem case5SourceBlock98RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry216.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry220.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry221.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry222.2))) && (((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry226.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry232.2)) && ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry233.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry243.2)))) = true := by decide +kernel

theorem case5SourceBlock98RowsPart6Item0 : case5RowOk ((98,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock98KeysPart6Item0 : decide (((98,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216 (by decide))

theorem case5SourceBlock98RowsPart6Item1 : case5RowOk ((98,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock98KeysPart6Item1 : decide (((98,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock98RowsPart6Item2 : case5RowOk ((98,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock98KeysPart6Item2 : decide (((98,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock98RowsPart6Item3 : case5RowOk ((98,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock98KeysPart6Item3 : decide (((98,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222 (by decide))

theorem case5SourceBlock98RowsPart6 : case5RowsForBlock98Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part6, List.all_cons, List.all_nil, case5SourceBlock98RowsPart6Item0, case5SourceBlock98RowsPart6Item1, case5SourceBlock98RowsPart6Item2, case5SourceBlock98RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart6 :
    case5RowsForBlock98Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart6Item0 (case5BoolAndTrue case5SourceBlock98KeysPart6Item1 (case5BoolAndTrue case5SourceBlock98KeysPart6Item2 (case5BoolAndTrue case5SourceBlock98KeysPart6Item3 rfl))))

theorem case5SourceBlock98RowsPart7Item0 : case5RowOk ((98,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock98KeysPart7Item0 : decide (((98,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226 (by decide))

theorem case5SourceBlock98RowsPart7Item1 : case5RowOk ((98,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock98KeysPart7Item1 : decide (((98,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232 (by decide))

theorem case5SourceBlock98RowsPart7Item2 : case5RowOk ((98,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock98KeysPart7Item2 : decide (((98,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233 (by decide))

theorem case5SourceBlock98RowsPart7Item3 : case5RowOk ((98,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock98RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock98KeysPart7Item3 : decide (((98,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock98RowsPart7 : case5RowsForBlock98Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part7, List.all_cons, List.all_nil, case5SourceBlock98RowsPart7Item0, case5SourceBlock98RowsPart7Item1, case5SourceBlock98RowsPart7Item2, case5SourceBlock98RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock98KeysPart7 :
    case5RowsForBlock98Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart7Item0 (case5BoolAndTrue case5SourceBlock98KeysPart7Item1 (case5BoolAndTrue case5SourceBlock98KeysPart7Item2 (case5BoolAndTrue case5SourceBlock98KeysPart7Item3 rfl))))

private theorem case5SourceBlock98RowsPart8Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 98) case5BEntry265.2)) = true := by decide +kernel

theorem case5SourceBlock98RowsPart8Item0 : case5RowOk ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock98RowsPart8Item0_batch).1)
theorem case5SourceBlock98KeysPart8Item0 : decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock98RowsPart8Item1 : case5RowOk ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock98RowsPart8Item0_batch).2)
theorem case5SourceBlock98KeysPart8Item1 : decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((98,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock98RowsPart8 : case5RowsForBlock98Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock98Part8, List.all_cons, List.all_nil, case5SourceBlock98RowsPart8Item0, case5SourceBlock98RowsPart8Item1, Bool.true_and]

theorem case5SourceBlock98KeysPart8 :
    case5RowsForBlock98Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((98,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((98,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock98KeysPart8Item0 (case5BoolAndTrue case5SourceBlock98KeysPart8Item1 rfl))

theorem case5SourceBlock98Rows :
    case5RangeCheck case5ActualBlockRowsOK 98 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock98.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock98RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock98RowsPart0 p hp

theorem case5SourceBlock98Keys :
    case5RangeCheck case5ActualBlockKeysOK 98 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock98.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock98 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock98KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock98KeysPart0 p hp


theorem case5SourceBlock99Enum :
    case5RangeCheck case5RowBlockCheck 99 1 = true :=
  case5BoundedRows_check 99 (by decide +kernel)

private theorem case5SourceBlock99RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry188.2)))) = true := by decide +kernel

theorem case5SourceBlock99RowsPart0Item0 : case5RowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock99KeysPart0Item0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock99RowsPart0Item1 : case5RowOk ((99,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock99KeysPart0Item1 : decide (((99,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock99RowsPart0Item2 : case5RowOk ((99,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock99KeysPart0Item2 : decide (((99,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock99RowsPart0Item3 : case5RowOk ((99,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock99KeysPart0Item3 : decide (((99,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock99RowsPart0 : case5RowsForBlock99Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock99Part0, List.all_cons, List.all_nil, case5SourceBlock99RowsPart0Item0, case5SourceBlock99RowsPart0Item1, case5SourceBlock99RowsPart0Item2, case5SourceBlock99RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock99KeysPart0 :
    case5RowsForBlock99Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock99KeysPart0Item0 (case5BoolAndTrue case5SourceBlock99KeysPart0Item1 (case5BoolAndTrue case5SourceBlock99KeysPart0Item2 (case5BoolAndTrue case5SourceBlock99KeysPart0Item3 rfl))))

theorem case5SourceBlock99RowsPart1Item0 : case5RowOk ((99,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock99KeysPart1Item0 : decide (((99,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock99RowsPart1Item1 : case5RowOk ((99,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock99KeysPart1Item1 : decide (((99,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock99RowsPart1Item2 : case5RowOk ((99,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock99KeysPart1Item2 : decide (((99,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock99RowsPart1Item3 : case5RowOk ((99,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock99KeysPart1Item3 : decide (((99,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock99RowsPart1 : case5RowsForBlock99Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock99Part1, List.all_cons, List.all_nil, case5SourceBlock99RowsPart1Item0, case5SourceBlock99RowsPart1Item1, case5SourceBlock99RowsPart1Item2, case5SourceBlock99RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock99KeysPart1 :
    case5RowsForBlock99Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock99KeysPart1Item0 (case5BoolAndTrue case5SourceBlock99KeysPart1Item1 (case5BoolAndTrue case5SourceBlock99KeysPart1Item2 (case5BoolAndTrue case5SourceBlock99KeysPart1Item3 rfl))))

private theorem case5SourceBlock99RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry190.2)) && ((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry197.2))) && (((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry266.2)))) = true := by decide +kernel

theorem case5SourceBlock99RowsPart2Item0 : case5RowOk ((99,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock99KeysPart2Item0 : decide (((99,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock99RowsPart2Item1 : case5RowOk ((99,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock99KeysPart2Item1 : decide (((99,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock99RowsPart2Item2 : case5RowOk ((99,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock99KeysPart2Item2 : decide (((99,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock99RowsPart2Item3 : case5RowOk ((99,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock99KeysPart2Item3 : decide (((99,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock99RowsPart2 : case5RowsForBlock99Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock99Part2, List.all_cons, List.all_nil, case5SourceBlock99RowsPart2Item0, case5SourceBlock99RowsPart2Item1, case5SourceBlock99RowsPart2Item2, case5SourceBlock99RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock99KeysPart2 :
    case5RowsForBlock99Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock99KeysPart2Item0 (case5BoolAndTrue case5SourceBlock99KeysPart2Item1 (case5BoolAndTrue case5SourceBlock99KeysPart2Item2 (case5BoolAndTrue case5SourceBlock99KeysPart2Item3 rfl))))

theorem case5SourceBlock99RowsPart3Item0 : case5RowOk ((99,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock99KeysPart3Item0 : decide (((99,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock99RowsPart3Item1 : case5RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock99KeysPart3Item1 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock99RowsPart3Item2 : case5RowOk ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock99KeysPart3Item2 : decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock99RowsPart3Item3 : case5RowOk ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock99RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock99KeysPart3Item3 : decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock99RowsPart3 : case5RowsForBlock99Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock99Part3, List.all_cons, List.all_nil, case5SourceBlock99RowsPart3Item0, case5SourceBlock99RowsPart3Item1, case5SourceBlock99RowsPart3Item2, case5SourceBlock99RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock99KeysPart3 :
    case5RowsForBlock99Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock99KeysPart3Item0 (case5BoolAndTrue case5SourceBlock99KeysPart3Item1 (case5BoolAndTrue case5SourceBlock99KeysPart3Item2 (case5BoolAndTrue case5SourceBlock99KeysPart3Item3 rfl))))

private theorem case5SourceBlock99RowsPart4Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 99) case5BEntry269.2) = true := by decide +kernel

theorem case5SourceBlock99RowsPart4Item0 : case5RowOk ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero case5SourceBlock99RowsPart4Item0_batch)
theorem case5SourceBlock99KeysPart4Item0 : decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock99RowsPart4 : case5RowsForBlock99Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock99Part4, List.all_cons, List.all_nil, case5SourceBlock99RowsPart4Item0, Bool.true_and]

theorem case5SourceBlock99KeysPart4 :
    case5RowsForBlock99Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock99KeysPart4Item0 rfl)

theorem case5SourceBlock99Rows :
    case5RangeCheck case5ActualBlockRowsOK 99 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock99.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock99RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock99RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock99RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock99RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock99RowsPart0 p hp

theorem case5SourceBlock99Keys :
    case5RangeCheck case5ActualBlockKeysOK 99 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock99.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock99 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock99KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock99KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock99KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock99KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock99KeysPart0 p hp


theorem case5SourceBlock100Enum :
    case5RangeCheck case5RowBlockCheck 100 1 = true :=
  case5BoundedRows_check 100 (by decide +kernel)

private theorem case5SourceBlock100RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry188.2)) && ((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry265.2)))) = true := by decide +kernel

theorem case5SourceBlock100RowsPart0Item0 : case5RowOk ((100,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock100KeysPart0Item0 : decide (((100,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock100RowsPart0Item1 : case5RowOk ((100,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock100KeysPart0Item1 : decide (((100,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock100RowsPart0Item2 : case5RowOk ((100,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock100KeysPart0Item2 : decide (((100,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock100RowsPart0Item3 : case5RowOk ((100,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock100KeysPart0Item3 : decide (((100,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock100RowsPart0 : case5RowsForBlock100Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock100Part0, List.all_cons, List.all_nil, case5SourceBlock100RowsPart0Item0, case5SourceBlock100RowsPart0Item1, case5SourceBlock100RowsPart0Item2, case5SourceBlock100RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock100KeysPart0 :
    case5RowsForBlock100Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock100KeysPart0Item0 (case5BoolAndTrue case5SourceBlock100KeysPart0Item1 (case5BoolAndTrue case5SourceBlock100KeysPart0Item2 (case5BoolAndTrue case5SourceBlock100KeysPart0Item3 rfl))))

theorem case5SourceBlock100RowsPart1Item0 : case5RowOk ((100,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock100KeysPart1Item0 : decide (((100,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock100RowsPart1Item1 : case5RowOk ((100,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock100KeysPart1Item1 : decide (((100,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock100RowsPart1Item2 : case5RowOk ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock100KeysPart1Item2 : decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock100RowsPart1Item3 : case5RowOk ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock100KeysPart1Item3 : decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock100RowsPart1 : case5RowsForBlock100Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock100Part1, List.all_cons, List.all_nil, case5SourceBlock100RowsPart1Item0, case5SourceBlock100RowsPart1Item1, case5SourceBlock100RowsPart1Item2, case5SourceBlock100RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock100KeysPart1 :
    case5RowsForBlock100Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock100KeysPart1Item0 (case5BoolAndTrue case5SourceBlock100KeysPart1Item1 (case5BoolAndTrue case5SourceBlock100KeysPart1Item2 (case5BoolAndTrue case5SourceBlock100KeysPart1Item3 rfl))))

private theorem case5SourceBlock100RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 100) case5BEntry270.2))) = true := by decide +kernel

theorem case5SourceBlock100RowsPart2Item0 : case5RowOk ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart2Item0_batch).1).1)
theorem case5SourceBlock100KeysPart2Item0 : decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock100RowsPart2Item1 : case5RowOk ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart2Item0_batch).1).2)
theorem case5SourceBlock100KeysPart2Item1 : decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock100RowsPart2Item2 : case5RowOk ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart2Item0_batch).2).1)
theorem case5SourceBlock100KeysPart2Item2 : decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock100RowsPart2Item3 : case5RowOk ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock100RowsPart2Item0_batch).2).2)
theorem case5SourceBlock100KeysPart2Item3 : decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((100,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock100RowsPart2 : case5RowsForBlock100Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock100Part2, List.all_cons, List.all_nil, case5SourceBlock100RowsPart2Item0, case5SourceBlock100RowsPart2Item1, case5SourceBlock100RowsPart2Item2, case5SourceBlock100RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock100KeysPart2 :
    case5RowsForBlock100Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((100,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((100,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock100KeysPart2Item0 (case5BoolAndTrue case5SourceBlock100KeysPart2Item1 (case5BoolAndTrue case5SourceBlock100KeysPart2Item2 (case5BoolAndTrue case5SourceBlock100KeysPart2Item3 rfl))))

theorem case5SourceBlock100Rows :
    case5RangeCheck case5ActualBlockRowsOK 100 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock100.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock100RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock100RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock100RowsPart0 p hp

theorem case5SourceBlock100Keys :
    case5RangeCheck case5ActualBlockKeysOK 100 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock100.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock100 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock100KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock100KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock100KeysPart0 p hp


theorem case5SourceBlock101Enum :
    case5RangeCheck case5RowBlockCheck 101 1 = true :=
  case5BoundedRows_check 101 (by decide +kernel)

private theorem case5SourceBlock101RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry265.2))) && (((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock101RowsPart0Item0 : case5RowOk ((101,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock101KeysPart0Item0 : decide (((101,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock101RowsPart0Item1 : case5RowOk ((101,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock101KeysPart0Item1 : decide (((101,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock101RowsPart0Item2 : case5RowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock101KeysPart0Item2 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock101RowsPart0Item3 : case5RowOk ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock101KeysPart0Item3 : decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock101RowsPart0 : case5RowsForBlock101Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock101Part0, List.all_cons, List.all_nil, case5SourceBlock101RowsPart0Item0, case5SourceBlock101RowsPart0Item1, case5SourceBlock101RowsPart0Item2, case5SourceBlock101RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock101KeysPart0 :
    case5RowsForBlock101Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock101KeysPart0Item0 (case5BoolAndTrue case5SourceBlock101KeysPart0Item1 (case5BoolAndTrue case5SourceBlock101KeysPart0Item2 (case5BoolAndTrue case5SourceBlock101KeysPart0Item3 rfl))))

theorem case5SourceBlock101RowsPart1Item0 : case5RowOk ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock101KeysPart1Item0 : decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock101RowsPart1Item1 : case5RowOk ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock101KeysPart1Item1 : decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock101RowsPart1Item2 : case5RowOk ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock101KeysPart1Item2 : decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock101RowsPart1Item3 : case5RowOk ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock101KeysPart1Item3 : decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock101RowsPart1 : case5RowsForBlock101Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock101Part1, List.all_cons, List.all_nil, case5SourceBlock101RowsPart1Item0, case5SourceBlock101RowsPart1Item1, case5SourceBlock101RowsPart1Item2, case5SourceBlock101RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock101KeysPart1 :
    case5RowsForBlock101Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock101KeysPart1Item0 (case5BoolAndTrue case5SourceBlock101KeysPart1Item1 (case5BoolAndTrue case5SourceBlock101KeysPart1Item2 (case5BoolAndTrue case5SourceBlock101KeysPart1Item3 rfl))))

private theorem case5SourceBlock101RowsPart2Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry270.2) && ((sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 101) case5BEntry272.2))) = true := by decide +kernel

theorem case5SourceBlock101RowsPart2Item0 : case5RowOk ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock101RowsPart2Item0_batch).1)
theorem case5SourceBlock101KeysPart2Item0 : decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock101RowsPart2Item1 : case5RowOk ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart2Item0_batch).2).1)
theorem case5SourceBlock101KeysPart2Item1 : decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock101RowsPart2Item2 : case5RowOk ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock101RowsPart2Item0_batch).2).2)
theorem case5SourceBlock101KeysPart2Item2 : decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((101,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock101RowsPart2 : case5RowsForBlock101Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock101Part2, List.all_cons, List.all_nil, case5SourceBlock101RowsPart2Item0, case5SourceBlock101RowsPart2Item1, case5SourceBlock101RowsPart2Item2, Bool.true_and]

theorem case5SourceBlock101KeysPart2 :
    case5RowsForBlock101Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((101,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((101,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true))) = true
  exact (case5BoolAndTrue case5SourceBlock101KeysPart2Item0 (case5BoolAndTrue case5SourceBlock101KeysPart2Item1 (case5BoolAndTrue case5SourceBlock101KeysPart2Item2 rfl)))

theorem case5SourceBlock101Rows :
    case5RangeCheck case5ActualBlockRowsOK 101 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock101.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock101RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock101RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock101RowsPart0 p hp

theorem case5SourceBlock101Keys :
    case5RangeCheck case5ActualBlockKeysOK 101 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock101.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock101 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock101KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock101KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock101KeysPart0 p hp


theorem case5SourceBlock102Enum :
    case5RangeCheck case5RowBlockCheck 102 1 = true :=
  case5BoundedRows_check 102 (by decide +kernel)

private theorem case5SourceBlock102RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock102RowsPart0Item0 : case5RowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock102KeysPart0Item0 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock102RowsPart0Item1 : case5RowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock102KeysPart0Item1 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock102RowsPart0Item2 : case5RowOk ((102,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock102KeysPart0Item2 : decide (((102,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock102RowsPart0Item3 : case5RowOk ((102,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock102KeysPart0Item3 : decide (((102,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock102RowsPart0 : case5RowsForBlock102Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock102Part0, List.all_cons, List.all_nil, case5SourceBlock102RowsPart0Item0, case5SourceBlock102RowsPart0Item1, case5SourceBlock102RowsPart0Item2, case5SourceBlock102RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock102KeysPart0 :
    case5RowsForBlock102Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock102KeysPart0Item0 (case5BoolAndTrue case5SourceBlock102KeysPart0Item1 (case5BoolAndTrue case5SourceBlock102KeysPart0Item2 (case5BoolAndTrue case5SourceBlock102KeysPart0Item3 rfl))))

theorem case5SourceBlock102RowsPart1Item0 : case5RowOk ((102,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock102KeysPart1Item0 : decide (((102,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock102RowsPart1Item1 : case5RowOk ((102,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock102KeysPart1Item1 : decide (((102,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock102RowsPart1Item2 : case5RowOk ((102,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock102KeysPart1Item2 : decide (((102,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock102RowsPart1Item3 : case5RowOk ((102,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock102KeysPart1Item3 : decide (((102,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock102RowsPart1 : case5RowsForBlock102Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock102Part1, List.all_cons, List.all_nil, case5SourceBlock102RowsPart1Item0, case5SourceBlock102RowsPart1Item1, case5SourceBlock102RowsPart1Item2, case5SourceBlock102RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock102KeysPart1 :
    case5RowsForBlock102Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock102KeysPart1Item0 (case5BoolAndTrue case5SourceBlock102KeysPart1Item1 (case5BoolAndTrue case5SourceBlock102KeysPart1Item2 (case5BoolAndTrue case5SourceBlock102KeysPart1Item3 rfl))))

private theorem case5SourceBlock102RowsPart2Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry272.2) && ((sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry276.2) && (sparseRow (case5LookupBlock case5BlockCache 102) case5BEntry288.2)))) = true := by decide +kernel

theorem case5SourceBlock102RowsPart2Item0 : case5RowOk ((102,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart2Item0_batch).1).1)
theorem case5SourceBlock102KeysPart2Item0 : decide (((102,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock102RowsPart2Item1 : case5RowOk ((102,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart2Item0_batch).1).2)
theorem case5SourceBlock102KeysPart2Item1 : decide (((102,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock102RowsPart2Item2 : case5RowOk ((102,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart2Item0_batch).2).1)
theorem case5SourceBlock102KeysPart2Item2 : decide (((102,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock102RowsPart2Item3 : case5RowOk ((102,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock102KeysPart2Item3 : decide (((102,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock102RowsPart2 : case5RowsForBlock102Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock102Part2, List.all_cons, List.all_nil, case5SourceBlock102RowsPart2Item0, case5SourceBlock102RowsPart2Item1, case5SourceBlock102RowsPart2Item2, case5SourceBlock102RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock102KeysPart2 :
    case5RowsForBlock102Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((102,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock102KeysPart2Item0 (case5BoolAndTrue case5SourceBlock102KeysPart2Item1 (case5BoolAndTrue case5SourceBlock102KeysPart2Item2 (case5BoolAndTrue case5SourceBlock102KeysPart2Item3 rfl))))

theorem case5SourceBlock102RowsPart3Item0 : case5RowOk ((102,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((102,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock102RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock102KeysPart3Item0 : decide (((102,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((102,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock102RowsPart3 : case5RowsForBlock102Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock102Part3, List.all_cons, List.all_nil, case5SourceBlock102RowsPart3Item0, Bool.true_and]

theorem case5SourceBlock102KeysPart3 :
    case5RowsForBlock102Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((102,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock102KeysPart3Item0 rfl)

theorem case5SourceBlock102Rows :
    case5RangeCheck case5ActualBlockRowsOK 102 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock102.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock102RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock102RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock102RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock102RowsPart0 p hp

theorem case5SourceBlock102Keys :
    case5RangeCheck case5ActualBlockKeysOK 102 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock102.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock102 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock102KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock102KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock102KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock102KeysPart0 p hp


theorem case5SourceBlock103Enum :
    case5RangeCheck case5RowBlockCheck 103 1 = true :=
  case5BoundedRows_check 103 (by decide +kernel)

private theorem case5SourceBlock103RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry267.2))) && (((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry278.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock103RowsPart0Item0 : case5RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock103KeysPart0Item0 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock103RowsPart0Item1 : case5RowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock103KeysPart0Item1 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock103RowsPart0Item2 : case5RowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock103KeysPart0Item2 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock103RowsPart0Item3 : case5RowOk ((103,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock103KeysPart0Item3 : decide (((103,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock103RowsPart0 : case5RowsForBlock103Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock103Part0, List.all_cons, List.all_nil, case5SourceBlock103RowsPart0Item0, case5SourceBlock103RowsPart0Item1, case5SourceBlock103RowsPart0Item2, case5SourceBlock103RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock103KeysPart0 :
    case5RowsForBlock103Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock103KeysPart0Item0 (case5BoolAndTrue case5SourceBlock103KeysPart0Item1 (case5BoolAndTrue case5SourceBlock103KeysPart0Item2 (case5BoolAndTrue case5SourceBlock103KeysPart0Item3 rfl))))

theorem case5SourceBlock103RowsPart1Item0 : case5RowOk ((103,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock103KeysPart1Item0 : decide (((103,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock103RowsPart1Item1 : case5RowOk ((103,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock103KeysPart1Item1 : decide (((103,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock103RowsPart1Item2 : case5RowOk ((103,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock103KeysPart1Item2 : decide (((103,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry278 case5BEntryMem278 (by decide))

theorem case5SourceBlock103RowsPart1Item3 : case5RowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock103KeysPart1Item3 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock103RowsPart1 : case5RowsForBlock103Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock103Part1, List.all_cons, List.all_nil, case5SourceBlock103RowsPart1Item0, case5SourceBlock103RowsPart1Item1, case5SourceBlock103RowsPart1Item2, case5SourceBlock103RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock103KeysPart1 :
    case5RowsForBlock103Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock103KeysPart1Item0 (case5BoolAndTrue case5SourceBlock103KeysPart1Item1 (case5BoolAndTrue case5SourceBlock103KeysPart1Item2 (case5BoolAndTrue case5SourceBlock103KeysPart1Item3 rfl))))

private theorem case5SourceBlock103RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry270.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry271.2)) && ((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry275.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry279.2))) && (((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry276.2)) && ((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry280.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry281.2)))) = true := by decide +kernel

theorem case5SourceBlock103RowsPart2Item0 : case5RowOk ((103,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock103KeysPart2Item0 : decide (((103,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock103RowsPart2Item1 : case5RowOk ((103,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock103KeysPart2Item1 : decide (((103,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock103RowsPart2Item2 : case5RowOk ((103,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock103KeysPart2Item2 : decide (((103,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock103RowsPart2Item3 : case5RowOk ((103,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock103KeysPart2Item3 : decide (((103,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry279 case5BEntryMem279 (by decide))

theorem case5SourceBlock103RowsPart2 : case5RowsForBlock103Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock103Part2, List.all_cons, List.all_nil, case5SourceBlock103RowsPart2Item0, case5SourceBlock103RowsPart2Item1, case5SourceBlock103RowsPart2Item2, case5SourceBlock103RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock103KeysPart2 :
    case5RowsForBlock103Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock103KeysPart2Item0 (case5BoolAndTrue case5SourceBlock103KeysPart2Item1 (case5BoolAndTrue case5SourceBlock103KeysPart2Item2 (case5BoolAndTrue case5SourceBlock103KeysPart2Item3 rfl))))

theorem case5SourceBlock103RowsPart3Item0 : case5RowOk ((103,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock103KeysPart3Item0 : decide (((103,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock103RowsPart3Item1 : case5RowOk ((103,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock103KeysPart3Item1 : decide (((103,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock103RowsPart3Item2 : case5RowOk ((103,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock103KeysPart3Item2 : decide (((103,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry280 case5BEntryMem280 (by decide))

theorem case5SourceBlock103RowsPart3Item3 : case5RowOk ((103,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock103KeysPart3Item3 : decide (((103,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry281 case5BEntryMem281 (by decide))

theorem case5SourceBlock103RowsPart3 : case5RowsForBlock103Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock103Part3, List.all_cons, List.all_nil, case5SourceBlock103RowsPart3Item0, case5SourceBlock103RowsPart3Item1, case5SourceBlock103RowsPart3Item2, case5SourceBlock103RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock103KeysPart3 :
    case5RowsForBlock103Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock103KeysPart3Item0 (case5BoolAndTrue case5SourceBlock103KeysPart3Item1 (case5BoolAndTrue case5SourceBlock103KeysPart3Item2 (case5BoolAndTrue case5SourceBlock103KeysPart3Item3 rfl))))

private theorem case5SourceBlock103RowsPart4Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry288.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry289.2)) && ((sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry297.2) && (sparseRow (case5LookupBlock case5BlockCache 103) case5BEntry299.2))) = true := by decide +kernel

theorem case5SourceBlock103RowsPart4Item0 : case5RowOk ((103,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart4Item0_batch).1).1)
theorem case5SourceBlock103KeysPart4Item0 : decide (((103,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry288 case5BEntryMem288 (by decide))

theorem case5SourceBlock103RowsPart4Item1 : case5RowOk ((103,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart4Item0_batch).1).2)
theorem case5SourceBlock103KeysPart4Item1 : decide (((103,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry289 case5BEntryMem289 (by decide))

theorem case5SourceBlock103RowsPart4Item2 : case5RowOk ((103,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart4Item0_batch).2).1)
theorem case5SourceBlock103KeysPart4Item2 : decide (((103,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry297 case5BEntryMem297 (by decide))

theorem case5SourceBlock103RowsPart4Item3 : case5RowOk ((103,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((103,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock103RowsPart4Item0_batch).2).2)
theorem case5SourceBlock103KeysPart4Item3 : decide (((103,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((103,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry299 case5BEntryMem299 (by decide))

theorem case5SourceBlock103RowsPart4 : case5RowsForBlock103Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock103Part4, List.all_cons, List.all_nil, case5SourceBlock103RowsPart4Item0, case5SourceBlock103RowsPart4Item1, case5SourceBlock103RowsPart4Item2, case5SourceBlock103RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock103KeysPart4 :
    case5RowsForBlock103Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((103,⟨3,1,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((103,⟨3,1,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock103KeysPart4Item0 (case5BoolAndTrue case5SourceBlock103KeysPart4Item1 (case5BoolAndTrue case5SourceBlock103KeysPart4Item2 (case5BoolAndTrue case5SourceBlock103KeysPart4Item3 rfl))))

theorem case5SourceBlock103Rows :
    case5RangeCheck case5ActualBlockRowsOK 103 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock103.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock103RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock103RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock103RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock103RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock103RowsPart0 p hp

theorem case5SourceBlock103Keys :
    case5RangeCheck case5ActualBlockKeysOK 103 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock103.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock103 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock103KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock103KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock103KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock103KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock103KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
