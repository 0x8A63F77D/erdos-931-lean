module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock91Enum :
    case5RangeCheck case5RowBlockCheck 91 1 = true :=
  case5BoundedRows_check 91 (by decide +kernel)

private theorem case5SourceBlock91RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart0Item0 : case5RowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart0Item0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock91RowsPart0Item1 : case5RowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart0Item1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock91RowsPart0Item2 : case5RowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart0Item2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock91RowsPart0Item3 : case5RowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart0Item3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock91RowsPart0 : case5RowsForBlock91Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part0, List.all_cons, List.all_nil, case5SourceBlock91RowsPart0Item0, case5SourceBlock91RowsPart0Item1, case5SourceBlock91RowsPart0Item2, case5SourceBlock91RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart0 :
    case5RowsForBlock91Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart0Item0 (case5BoolAndTrue case5SourceBlock91KeysPart0Item1 (case5BoolAndTrue case5SourceBlock91KeysPart0Item2 (case5BoolAndTrue case5SourceBlock91KeysPart0Item3 rfl))))

theorem case5SourceBlock91RowsPart1Item0 : case5RowOk ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart1Item0 : decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock91RowsPart1Item1 : case5RowOk ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart1Item1 : decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock91RowsPart1Item2 : case5RowOk ((91,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart1Item2 : decide (((91,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock91RowsPart1Item3 : case5RowOk ((91,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart1Item3 : decide (((91,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock91RowsPart1 : case5RowsForBlock91Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part1, List.all_cons, List.all_nil, case5SourceBlock91RowsPart1Item0, case5SourceBlock91RowsPart1Item1, case5SourceBlock91RowsPart1Item2, case5SourceBlock91RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart1 :
    case5RowsForBlock91Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart1Item0 (case5BoolAndTrue case5SourceBlock91KeysPart1Item1 (case5BoolAndTrue case5SourceBlock91KeysPart1Item2 (case5BoolAndTrue case5SourceBlock91KeysPart1Item3 rfl))))

private theorem case5SourceBlock91RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry184.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry189.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry191.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry192.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry193.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart2Item0 : case5RowOk ((91,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart2Item0 : decide (((91,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184 (by decide))

theorem case5SourceBlock91RowsPart2Item1 : case5RowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart2Item1 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock91RowsPart2Item2 : case5RowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart2Item2 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock91RowsPart2Item3 : case5RowOk ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart2Item3 : decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock91RowsPart2 : case5RowsForBlock91Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part2, List.all_cons, List.all_nil, case5SourceBlock91RowsPart2Item0, case5SourceBlock91RowsPart2Item1, case5SourceBlock91RowsPart2Item2, case5SourceBlock91RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart2 :
    case5RowsForBlock91Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart2Item0 (case5BoolAndTrue case5SourceBlock91KeysPart2Item1 (case5BoolAndTrue case5SourceBlock91KeysPart2Item2 (case5BoolAndTrue case5SourceBlock91KeysPart2Item3 rfl))))

theorem case5SourceBlock91RowsPart3Item0 : case5RowOk ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart3Item0 : decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock91RowsPart3Item1 : case5RowOk ((91,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart3Item1 : decide (((91,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock91RowsPart3Item2 : case5RowOk ((91,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart3Item2 : decide (((91,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock91RowsPart3Item3 : case5RowOk ((91,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart3Item3 : decide (((91,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193 (by decide))

theorem case5SourceBlock91RowsPart3 : case5RowsForBlock91Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part3, List.all_cons, List.all_nil, case5SourceBlock91RowsPart3Item0, case5SourceBlock91RowsPart3Item1, case5SourceBlock91RowsPart3Item2, case5SourceBlock91RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart3 :
    case5RowsForBlock91Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart3Item0 (case5BoolAndTrue case5SourceBlock91KeysPart3Item1 (case5BoolAndTrue case5SourceBlock91KeysPart3Item2 (case5BoolAndTrue case5SourceBlock91KeysPart3Item3 rfl))))

private theorem case5SourceBlock91RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry199.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry200.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry203.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry204.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry205.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart4Item0 : case5RowOk ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart4Item0 : decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock91RowsPart4Item1 : case5RowOk ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart4Item1 : decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock91RowsPart4Item2 : case5RowOk ((91,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart4Item2 : decide (((91,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock91RowsPart4Item3 : case5RowOk ((91,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart4Item3 : decide (((91,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock91RowsPart4 : case5RowsForBlock91Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part4, List.all_cons, List.all_nil, case5SourceBlock91RowsPart4Item0, case5SourceBlock91RowsPart4Item1, case5SourceBlock91RowsPart4Item2, case5SourceBlock91RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart4 :
    case5RowsForBlock91Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart4Item0 (case5BoolAndTrue case5SourceBlock91KeysPart4Item1 (case5BoolAndTrue case5SourceBlock91KeysPart4Item2 (case5BoolAndTrue case5SourceBlock91KeysPart4Item3 rfl))))

theorem case5SourceBlock91RowsPart5Item0 : case5RowOk ((91,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart5Item0 : decide (((91,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200 (by decide))

theorem case5SourceBlock91RowsPart5Item1 : case5RowOk ((91,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart5Item1 : decide (((91,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock91RowsPart5Item2 : case5RowOk ((91,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart5Item2 : decide (((91,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock91RowsPart5Item3 : case5RowOk ((91,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart5Item3 : decide (((91,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205 (by decide))

theorem case5SourceBlock91RowsPart5 : case5RowsForBlock91Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part5, List.all_cons, List.all_nil, case5SourceBlock91RowsPart5Item0, case5SourceBlock91RowsPart5Item1, case5SourceBlock91RowsPart5Item2, case5SourceBlock91RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart5 :
    case5RowsForBlock91Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart5Item0 (case5BoolAndTrue case5SourceBlock91KeysPart5Item1 (case5BoolAndTrue case5SourceBlock91KeysPart5Item2 (case5BoolAndTrue case5SourceBlock91KeysPart5Item3 rfl))))

private theorem case5SourceBlock91RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry208.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry212.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry213.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry214.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry215.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry216.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry217.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry220.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart6Item0 : case5RowOk ((91,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart6Item0 : decide (((91,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208 (by decide))

theorem case5SourceBlock91RowsPart6Item1 : case5RowOk ((91,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart6Item1 : decide (((91,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock91RowsPart6Item2 : case5RowOk ((91,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart6Item2 : decide (((91,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock91RowsPart6Item3 : case5RowOk ((91,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart6Item3 : decide (((91,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock91RowsPart6 : case5RowsForBlock91Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part6, List.all_cons, List.all_nil, case5SourceBlock91RowsPart6Item0, case5SourceBlock91RowsPart6Item1, case5SourceBlock91RowsPart6Item2, case5SourceBlock91RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart6 :
    case5RowsForBlock91Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart6Item0 (case5BoolAndTrue case5SourceBlock91KeysPart6Item1 (case5BoolAndTrue case5SourceBlock91KeysPart6Item2 (case5BoolAndTrue case5SourceBlock91KeysPart6Item3 rfl))))

theorem case5SourceBlock91RowsPart7Item0 : case5RowOk ((91,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart7Item0 : decide (((91,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock91RowsPart7Item1 : case5RowOk ((91,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart7Item1 : decide (((91,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216 (by decide))

theorem case5SourceBlock91RowsPart7Item2 : case5RowOk ((91,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart7Item2 : decide (((91,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217 (by decide))

theorem case5SourceBlock91RowsPart7Item3 : case5RowOk ((91,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart7Item3 : decide (((91,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock91RowsPart7 : case5RowsForBlock91Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part7, List.all_cons, List.all_nil, case5SourceBlock91RowsPart7Item0, case5SourceBlock91RowsPart7Item1, case5SourceBlock91RowsPart7Item2, case5SourceBlock91RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart7 :
    case5RowsForBlock91Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart7Item0 (case5BoolAndTrue case5SourceBlock91KeysPart7Item1 (case5BoolAndTrue case5SourceBlock91KeysPart7Item2 (case5BoolAndTrue case5SourceBlock91KeysPart7Item3 rfl))))

private theorem case5SourceBlock91RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry221.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry222.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry223.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry226.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry227.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry232.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry233.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry234.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart8Item0 : case5RowOk ((91,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart8Item0 : decide (((91,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock91RowsPart8Item1 : case5RowOk ((91,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart8Item1 : decide (((91,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222 (by decide))

theorem case5SourceBlock91RowsPart8Item2 : case5RowOk ((91,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart8Item2 : decide (((91,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223 (by decide))

theorem case5SourceBlock91RowsPart8Item3 : case5RowOk ((91,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart8Item3 : decide (((91,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226 (by decide))

theorem case5SourceBlock91RowsPart8 : case5RowsForBlock91Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part8, List.all_cons, List.all_nil, case5SourceBlock91RowsPart8Item0, case5SourceBlock91RowsPart8Item1, case5SourceBlock91RowsPart8Item2, case5SourceBlock91RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart8 :
    case5RowsForBlock91Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart8Item0 (case5BoolAndTrue case5SourceBlock91KeysPart8Item1 (case5BoolAndTrue case5SourceBlock91KeysPart8Item2 (case5BoolAndTrue case5SourceBlock91KeysPart8Item3 rfl))))

theorem case5SourceBlock91RowsPart9Item0 : case5RowOk ((91,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart9Item0 : decide (((91,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227 (by decide))

theorem case5SourceBlock91RowsPart9Item1 : case5RowOk ((91,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart9Item1 : decide (((91,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232 (by decide))

theorem case5SourceBlock91RowsPart9Item2 : case5RowOk ((91,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart9Item2 : decide (((91,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233 (by decide))

theorem case5SourceBlock91RowsPart9Item3 : case5RowOk ((91,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart9Item3 : decide (((91,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234 (by decide))

theorem case5SourceBlock91RowsPart9 : case5RowsForBlock91Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part9, List.all_cons, List.all_nil, case5SourceBlock91RowsPart9Item0, case5SourceBlock91RowsPart9Item1, case5SourceBlock91RowsPart9Item2, case5SourceBlock91RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart9 :
    case5RowsForBlock91Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart9Item0 (case5BoolAndTrue case5SourceBlock91KeysPart9Item1 (case5BoolAndTrue case5SourceBlock91KeysPart9Item2 (case5BoolAndTrue case5SourceBlock91KeysPart9Item3 rfl))))

private theorem case5SourceBlock91RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry237.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry243.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry244.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry245.2))) && (((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry250.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry266.2)))) = true := by decide +kernel

theorem case5SourceBlock91RowsPart10Item0 : case5RowOk ((91,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock91KeysPart10Item0 : decide (((91,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237 (by decide))

theorem case5SourceBlock91RowsPart10Item1 : case5RowOk ((91,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock91KeysPart10Item1 : decide (((91,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock91RowsPart10Item2 : case5RowOk ((91,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock91KeysPart10Item2 : decide (((91,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock91RowsPart10Item3 : case5RowOk ((91,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock91KeysPart10Item3 : decide (((91,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock91RowsPart10 : case5RowsForBlock91Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part10, List.all_cons, List.all_nil, case5SourceBlock91RowsPart10Item0, case5SourceBlock91RowsPart10Item1, case5SourceBlock91RowsPart10Item2, case5SourceBlock91RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart10 :
    case5RowsForBlock91Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart10Item0 (case5BoolAndTrue case5SourceBlock91KeysPart10Item1 (case5BoolAndTrue case5SourceBlock91KeysPart10Item2 (case5BoolAndTrue case5SourceBlock91KeysPart10Item3 rfl))))

theorem case5SourceBlock91RowsPart11Item0 : case5RowOk ((91,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock91KeysPart11Item0 : decide (((91,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock91RowsPart11Item1 : case5RowOk ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock91KeysPart11Item1 : decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock91RowsPart11Item2 : case5RowOk ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock91KeysPart11Item2 : decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock91RowsPart11Item3 : case5RowOk ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock91RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock91KeysPart11Item3 : decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock91RowsPart11 : case5RowsForBlock91Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part11, List.all_cons, List.all_nil, case5SourceBlock91RowsPart11Item0, case5SourceBlock91RowsPart11Item1, case5SourceBlock91RowsPart11Item2, case5SourceBlock91RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock91KeysPart11 :
    case5RowsForBlock91Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((91,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart11Item0 (case5BoolAndTrue case5SourceBlock91KeysPart11Item1 (case5BoolAndTrue case5SourceBlock91KeysPart11Item2 (case5BoolAndTrue case5SourceBlock91KeysPart11Item3 rfl))))

private theorem case5SourceBlock91RowsPart12Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 91) case5BEntry269.2) = true := by decide +kernel

theorem case5SourceBlock91RowsPart12Item0 : case5RowOk ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero case5SourceBlock91RowsPart12Item0_batch)
theorem case5SourceBlock91KeysPart12Item0 : decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((91,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock91RowsPart12 : case5RowsForBlock91Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock91Part12, List.all_cons, List.all_nil, case5SourceBlock91RowsPart12Item0, Bool.true_and]

theorem case5SourceBlock91KeysPart12 :
    case5RowsForBlock91Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((91,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock91KeysPart12Item0 rfl)

theorem case5SourceBlock91Rows :
    case5RangeCheck case5ActualBlockRowsOK 91 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock91.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock91RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock91RowsPart0 p hp

theorem case5SourceBlock91Keys :
    case5RangeCheck case5ActualBlockKeysOK 91 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock91.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock91 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock91KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock91KeysPart0 p hp


theorem case5SourceBlock92Enum :
    case5RangeCheck case5RowBlockCheck 92 1 = true :=
  case5BoundedRows_check 92 (by decide +kernel)

private theorem case5SourceBlock92RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry187.2)))) = true := by decide +kernel

theorem case5SourceBlock92RowsPart0Item0 : case5RowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock92KeysPart0Item0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock92RowsPart0Item1 : case5RowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock92KeysPart0Item1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock92RowsPart0Item2 : case5RowOk ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock92KeysPart0Item2 : decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock92RowsPart0Item3 : case5RowOk ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock92KeysPart0Item3 : decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock92RowsPart0 : case5RowsForBlock92Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part0, List.all_cons, List.all_nil, case5SourceBlock92RowsPart0Item0, case5SourceBlock92RowsPart0Item1, case5SourceBlock92RowsPart0Item2, case5SourceBlock92RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart0 :
    case5RowsForBlock92Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart0Item0 (case5BoolAndTrue case5SourceBlock92KeysPart0Item1 (case5BoolAndTrue case5SourceBlock92KeysPart0Item2 (case5BoolAndTrue case5SourceBlock92KeysPart0Item3 rfl))))

theorem case5SourceBlock92RowsPart1Item0 : case5RowOk ((92,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock92KeysPart1Item0 : decide (((92,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock92RowsPart1Item1 : case5RowOk ((92,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock92KeysPart1Item1 : decide (((92,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock92RowsPart1Item2 : case5RowOk ((92,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock92KeysPart1Item2 : decide (((92,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock92RowsPart1Item3 : case5RowOk ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock92KeysPart1Item3 : decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock92RowsPart1 : case5RowsForBlock92Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part1, List.all_cons, List.all_nil, case5SourceBlock92RowsPart1Item0, case5SourceBlock92RowsPart1Item1, case5SourceBlock92RowsPart1Item2, case5SourceBlock92RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart1 :
    case5RowsForBlock92Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart1Item0 (case5BoolAndTrue case5SourceBlock92KeysPart1Item1 (case5BoolAndTrue case5SourceBlock92KeysPart1Item2 (case5BoolAndTrue case5SourceBlock92KeysPart1Item3 rfl))))

private theorem case5SourceBlock92RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry189.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry190.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry191.2))) && (((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry197.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry203.2)))) = true := by decide +kernel

theorem case5SourceBlock92RowsPart2Item0 : case5RowOk ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock92KeysPart2Item0 : decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock92RowsPart2Item1 : case5RowOk ((92,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock92KeysPart2Item1 : decide (((92,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock92RowsPart2Item2 : case5RowOk ((92,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock92KeysPart2Item2 : decide (((92,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock92RowsPart2Item3 : case5RowOk ((92,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock92KeysPart2Item3 : decide (((92,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock92RowsPart2 : case5RowsForBlock92Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part2, List.all_cons, List.all_nil, case5SourceBlock92RowsPart2Item0, case5SourceBlock92RowsPart2Item1, case5SourceBlock92RowsPart2Item2, case5SourceBlock92RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart2 :
    case5RowsForBlock92Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart2Item0 (case5BoolAndTrue case5SourceBlock92KeysPart2Item1 (case5BoolAndTrue case5SourceBlock92KeysPart2Item2 (case5BoolAndTrue case5SourceBlock92KeysPart2Item3 rfl))))

theorem case5SourceBlock92RowsPart3Item0 : case5RowOk ((92,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock92KeysPart3Item0 : decide (((92,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock92RowsPart3Item1 : case5RowOk ((92,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock92KeysPart3Item1 : decide (((92,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock92RowsPart3Item2 : case5RowOk ((92,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock92KeysPart3Item2 : decide (((92,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock92RowsPart3Item3 : case5RowOk ((92,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock92KeysPart3Item3 : decide (((92,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock92RowsPart3 : case5RowsForBlock92Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part3, List.all_cons, List.all_nil, case5SourceBlock92RowsPart3Item0, case5SourceBlock92RowsPart3Item1, case5SourceBlock92RowsPart3Item2, case5SourceBlock92RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart3 :
    case5RowsForBlock92Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart3Item0 (case5BoolAndTrue case5SourceBlock92KeysPart3Item1 (case5BoolAndTrue case5SourceBlock92KeysPart3Item2 (case5BoolAndTrue case5SourceBlock92KeysPart3Item3 rfl))))

private theorem case5SourceBlock92RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry243.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry264.2))) && (((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry266.2)) && ((sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry269.2)))) = true := by decide +kernel

theorem case5SourceBlock92RowsPart4Item0 : case5RowOk ((92,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock92KeysPart4Item0 : decide (((92,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock92RowsPart4Item1 : case5RowOk ((92,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock92KeysPart4Item1 : decide (((92,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock92RowsPart4Item2 : case5RowOk ((92,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock92KeysPart4Item2 : decide (((92,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock92RowsPart4Item3 : case5RowOk ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock92KeysPart4Item3 : decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock92RowsPart4 : case5RowsForBlock92Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part4, List.all_cons, List.all_nil, case5SourceBlock92RowsPart4Item0, case5SourceBlock92RowsPart4Item1, case5SourceBlock92RowsPart4Item2, case5SourceBlock92RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart4 :
    case5RowsForBlock92Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart4Item0 (case5BoolAndTrue case5SourceBlock92KeysPart4Item1 (case5BoolAndTrue case5SourceBlock92KeysPart4Item2 (case5BoolAndTrue case5SourceBlock92KeysPart4Item3 rfl))))

theorem case5SourceBlock92RowsPart5Item0 : case5RowOk ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock92KeysPart5Item0 : decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock92RowsPart5Item1 : case5RowOk ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock92KeysPart5Item1 : decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock92RowsPart5Item2 : case5RowOk ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock92KeysPart5Item2 : decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock92RowsPart5Item3 : case5RowOk ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock92RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock92KeysPart5Item3 : decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock92RowsPart5 : case5RowsForBlock92Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part5, List.all_cons, List.all_nil, case5SourceBlock92RowsPart5Item0, case5SourceBlock92RowsPart5Item1, case5SourceBlock92RowsPart5Item2, case5SourceBlock92RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock92KeysPart5 :
    case5RowsForBlock92Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((92,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart5Item0 (case5BoolAndTrue case5SourceBlock92KeysPart5Item1 (case5BoolAndTrue case5SourceBlock92KeysPart5Item2 (case5BoolAndTrue case5SourceBlock92KeysPart5Item3 rfl))))

private theorem case5SourceBlock92RowsPart6Item0_batch :
    (sparseRow (case5LookupBlock case5BlockCache 92) case5BEntry270.2) = true := by decide +kernel

theorem case5SourceBlock92RowsPart6Item0 : case5RowOk ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero case5SourceBlock92RowsPart6Item0_batch)
theorem case5SourceBlock92KeysPart6Item0 : decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((92,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock92RowsPart6 : case5RowsForBlock92Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock92Part6, List.all_cons, List.all_nil, case5SourceBlock92RowsPart6Item0, Bool.true_and]

theorem case5SourceBlock92KeysPart6 :
    case5RowsForBlock92Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((92,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock92KeysPart6Item0 rfl)

theorem case5SourceBlock92Rows :
    case5RangeCheck case5ActualBlockRowsOK 92 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock92.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock92RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock92RowsPart0 p hp

theorem case5SourceBlock92Keys :
    case5RangeCheck case5ActualBlockKeysOK 92 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock92.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock92 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock92KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock92KeysPart0 p hp


theorem case5SourceBlock93Enum :
    case5RangeCheck case5RowBlockCheck 93 1 = true :=
  case5BoundedRows_check 93 (by decide +kernel)

private theorem case5SourceBlock93RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry187.2)) && ((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry188.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry189.2)))) = true := by decide +kernel

theorem case5SourceBlock93RowsPart0Item0 : case5RowOk ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock93KeysPart0Item0 : decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock93RowsPart0Item1 : case5RowOk ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock93KeysPart0Item1 : decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock93RowsPart0Item2 : case5RowOk ((93,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock93KeysPart0Item2 : decide (((93,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock93RowsPart0Item3 : case5RowOk ((93,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock93KeysPart0Item3 : decide (((93,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock93RowsPart0 : case5RowsForBlock93Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock93Part0, List.all_cons, List.all_nil, case5SourceBlock93RowsPart0Item0, case5SourceBlock93RowsPart0Item1, case5SourceBlock93RowsPart0Item2, case5SourceBlock93RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock93KeysPart0 :
    case5RowsForBlock93Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock93KeysPart0Item0 (case5BoolAndTrue case5SourceBlock93KeysPart0Item1 (case5BoolAndTrue case5SourceBlock93KeysPart0Item2 (case5BoolAndTrue case5SourceBlock93KeysPart0Item3 rfl))))

theorem case5SourceBlock93RowsPart1Item0 : case5RowOk ((93,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock93KeysPart1Item0 : decide (((93,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock93RowsPart1Item1 : case5RowOk ((93,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock93KeysPart1Item1 : decide (((93,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock93RowsPart1Item2 : case5RowOk ((93,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock93KeysPart1Item2 : decide (((93,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock93RowsPart1Item3 : case5RowOk ((93,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock93KeysPart1Item3 : decide (((93,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock93RowsPart1 : case5RowsForBlock93Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock93Part1, List.all_cons, List.all_nil, case5SourceBlock93RowsPart1Item0, case5SourceBlock93RowsPart1Item1, case5SourceBlock93RowsPart1Item2, case5SourceBlock93RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock93KeysPart1 :
    case5RowsForBlock93Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock93KeysPart1Item0 (case5BoolAndTrue case5SourceBlock93KeysPart1Item1 (case5BoolAndTrue case5SourceBlock93KeysPart1Item2 (case5BoolAndTrue case5SourceBlock93KeysPart1Item3 rfl))))

private theorem case5SourceBlock93RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry264.2)) && ((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry265.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry266.2))) && (((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry267.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry268.2)) && ((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry270.2)))) = true := by decide +kernel

theorem case5SourceBlock93RowsPart2Item0 : case5RowOk ((93,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock93KeysPart2Item0 : decide (((93,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock93RowsPart2Item1 : case5RowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock93KeysPart2Item1 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock93RowsPart2Item2 : case5RowOk ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock93KeysPart2Item2 : decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock93RowsPart2Item3 : case5RowOk ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock93KeysPart2Item3 : decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock93RowsPart2 : case5RowsForBlock93Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock93Part2, List.all_cons, List.all_nil, case5SourceBlock93RowsPart2Item0, case5SourceBlock93RowsPart2Item1, case5SourceBlock93RowsPart2Item2, case5SourceBlock93RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock93KeysPart2 :
    case5RowsForBlock93Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock93KeysPart2Item0 (case5BoolAndTrue case5SourceBlock93KeysPart2Item1 (case5BoolAndTrue case5SourceBlock93KeysPart2Item2 (case5BoolAndTrue case5SourceBlock93KeysPart2Item3 rfl))))

theorem case5SourceBlock93RowsPart3Item0 : case5RowOk ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock93KeysPart3Item0 : decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock93RowsPart3Item1 : case5RowOk ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock93KeysPart3Item1 : decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock93RowsPart3Item2 : case5RowOk ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock93KeysPart3Item2 : decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock93RowsPart3Item3 : case5RowOk ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock93RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock93KeysPart3Item3 : decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock93RowsPart3 : case5RowsForBlock93Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock93Part3, List.all_cons, List.all_nil, case5SourceBlock93RowsPart3Item0, case5SourceBlock93RowsPart3Item1, case5SourceBlock93RowsPart3Item2, case5SourceBlock93RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock93KeysPart3 :
    case5RowsForBlock93Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock93KeysPart3Item0 (case5BoolAndTrue case5SourceBlock93KeysPart3Item1 (case5BoolAndTrue case5SourceBlock93KeysPart3Item2 (case5BoolAndTrue case5SourceBlock93KeysPart3Item3 rfl))))

private theorem case5SourceBlock93RowsPart4Item0_batch :
    ((sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 93) case5BEntry272.2)) = true := by decide +kernel

theorem case5SourceBlock93RowsPart4Item0 : case5RowOk ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock93RowsPart4Item0_batch).1)
theorem case5SourceBlock93KeysPart4Item0 : decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock93RowsPart4Item1 : case5RowOk ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split case5SourceBlock93RowsPart4Item0_batch).2)
theorem case5SourceBlock93KeysPart4Item1 : decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((93,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock93RowsPart4 : case5RowsForBlock93Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock93Part4, List.all_cons, List.all_nil, case5SourceBlock93RowsPart4Item0, case5SourceBlock93RowsPart4Item1, Bool.true_and]

theorem case5SourceBlock93KeysPart4 :
    case5RowsForBlock93Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((93,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((93,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)) = true
  exact (case5BoolAndTrue case5SourceBlock93KeysPart4Item0 (case5BoolAndTrue case5SourceBlock93KeysPart4Item1 rfl))

theorem case5SourceBlock93Rows :
    case5RangeCheck case5ActualBlockRowsOK 93 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock93.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock93RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock93RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock93RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock93RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock93RowsPart0 p hp

theorem case5SourceBlock93Keys :
    case5RangeCheck case5ActualBlockKeysOK 93 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock93.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock93 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock93KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock93KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock93KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock93KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock93KeysPart0 p hp


theorem case5SourceBlock94Enum :
    case5RangeCheck case5RowBlockCheck 94 1 = true :=
  case5BoundedRows_check 94 (by decide +kernel)

private theorem case5SourceBlock94RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry187.2))) && (((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry267.2)))) = true := by decide +kernel

theorem case5SourceBlock94RowsPart0Item0 : case5RowOk ((94,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock94KeysPart0Item0 : decide (((94,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock94RowsPart0Item1 : case5RowOk ((94,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock94KeysPart0Item1 : decide (((94,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock94RowsPart0Item2 : case5RowOk ((94,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock94KeysPart0Item2 : decide (((94,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock94RowsPart0Item3 : case5RowOk ((94,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock94KeysPart0Item3 : decide (((94,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock94RowsPart0 : case5RowsForBlock94Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock94Part0, List.all_cons, List.all_nil, case5SourceBlock94RowsPart0Item0, case5SourceBlock94RowsPart0Item1, case5SourceBlock94RowsPart0Item2, case5SourceBlock94RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock94KeysPart0 :
    case5RowsForBlock94Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock94KeysPart0Item0 (case5BoolAndTrue case5SourceBlock94KeysPart0Item1 (case5BoolAndTrue case5SourceBlock94KeysPart0Item2 (case5BoolAndTrue case5SourceBlock94KeysPart0Item3 rfl))))

theorem case5SourceBlock94RowsPart1Item0 : case5RowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock94KeysPart1Item0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock94RowsPart1Item1 : case5RowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock94KeysPart1Item1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock94RowsPart1Item2 : case5RowOk ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock94KeysPart1Item2 : decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock94RowsPart1Item3 : case5RowOk ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock94KeysPart1Item3 : decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock94RowsPart1 : case5RowsForBlock94Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock94Part1, List.all_cons, List.all_nil, case5SourceBlock94RowsPart1Item0, case5SourceBlock94RowsPart1Item1, case5SourceBlock94RowsPart1Item2, case5SourceBlock94RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock94KeysPart1 :
    case5RowsForBlock94Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock94KeysPart1Item0 (case5BoolAndTrue case5SourceBlock94KeysPart1Item1 (case5BoolAndTrue case5SourceBlock94KeysPart1Item2 (case5BoolAndTrue case5SourceBlock94KeysPart1Item3 rfl))))

private theorem case5SourceBlock94RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry274.2)) && ((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry270.2))) && (((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry275.2)) && ((sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry272.2) && (sparseRow (case5LookupBlock case5BlockCache 94) case5BEntry276.2)))) = true := by decide +kernel

theorem case5SourceBlock94RowsPart2Item0 : case5RowOk ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock94KeysPart2Item0 : decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock94RowsPart2Item1 : case5RowOk ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock94KeysPart2Item1 : decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry274 case5BEntryMem274 (by decide))

theorem case5SourceBlock94RowsPart2Item2 : case5RowOk ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock94KeysPart2Item2 : decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock94RowsPart2Item3 : case5RowOk ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock94KeysPart2Item3 : decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock94RowsPart2 : case5RowsForBlock94Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock94Part2, List.all_cons, List.all_nil, case5SourceBlock94RowsPart2Item0, case5SourceBlock94RowsPart2Item1, case5SourceBlock94RowsPart2Item2, case5SourceBlock94RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock94KeysPart2 :
    case5RowsForBlock94Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock94KeysPart2Item0 (case5BoolAndTrue case5SourceBlock94KeysPart2Item1 (case5BoolAndTrue case5SourceBlock94KeysPart2Item2 (case5BoolAndTrue case5SourceBlock94KeysPart2Item3 rfl))))

theorem case5SourceBlock94RowsPart3Item0 : case5RowOk ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock94KeysPart3Item0 : decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock94RowsPart3Item1 : case5RowOk ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock94KeysPart3Item1 : decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry275 case5BEntryMem275 (by decide))

theorem case5SourceBlock94RowsPart3Item2 : case5RowOk ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock94KeysPart3Item2 : decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock94RowsPart3Item3 : case5RowOk ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock94RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock94KeysPart3Item3 : decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((94,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry276 case5BEntryMem276 (by decide))

theorem case5SourceBlock94RowsPart3 : case5RowsForBlock94Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock94Part3, List.all_cons, List.all_nil, case5SourceBlock94RowsPart3Item0, case5SourceBlock94RowsPart3Item1, case5SourceBlock94RowsPart3Item2, case5SourceBlock94RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock94KeysPart3 :
    case5RowsForBlock94Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((94,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((94,⟨3,1,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock94KeysPart3Item0 (case5BoolAndTrue case5SourceBlock94KeysPart3Item1 (case5BoolAndTrue case5SourceBlock94KeysPart3Item2 (case5BoolAndTrue case5SourceBlock94KeysPart3Item3 rfl))))

theorem case5SourceBlock94Rows :
    case5RangeCheck case5ActualBlockRowsOK 94 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock94.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock94RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock94RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock94RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock94RowsPart0 p hp

theorem case5SourceBlock94Keys :
    case5RangeCheck case5ActualBlockKeysOK 94 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock94.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock94 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock94KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock94KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock94KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock94KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
