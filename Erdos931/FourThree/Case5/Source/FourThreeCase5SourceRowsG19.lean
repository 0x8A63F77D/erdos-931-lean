module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowBoolCore
public import Erdos931.FourThree.Case5.Core.FourThreeCase5AllBlockCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5SourceBlock84Enum :
    case5RangeCheck case5RowBlockCheck 84 1 = true :=
  case5BoundedRows_check 84 (by decide +kernel)

private theorem case5SourceBlock84RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart0Item0 : case5RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart0Item0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock84RowsPart0Item1 : case5RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart0Item1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock84RowsPart0Item2 : case5RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart0Item2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock84RowsPart0Item3 : case5RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart0Item3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock84RowsPart0 : case5RowsForBlock84Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part0, List.all_cons, List.all_nil, case5SourceBlock84RowsPart0Item0, case5SourceBlock84RowsPart0Item1, case5SourceBlock84RowsPart0Item2, case5SourceBlock84RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart0 :
    case5RowsForBlock84Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart0Item0 (case5BoolAndTrue case5SourceBlock84KeysPart0Item1 (case5BoolAndTrue case5SourceBlock84KeysPart0Item2 (case5BoolAndTrue case5SourceBlock84KeysPart0Item3 rfl))))

theorem case5SourceBlock84RowsPart1Item0 : case5RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart1Item0 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock84RowsPart1Item1 : case5RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart1Item1 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock84RowsPart1Item2 : case5RowOk ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart1Item2 : decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock84RowsPart1Item3 : case5RowOk ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart1Item3 : decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock84RowsPart1 : case5RowsForBlock84Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part1, List.all_cons, List.all_nil, case5SourceBlock84RowsPart1Item0, case5SourceBlock84RowsPart1Item1, case5SourceBlock84RowsPart1Item2, case5SourceBlock84RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart1 :
    case5RowsForBlock84Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart1Item0 (case5BoolAndTrue case5SourceBlock84KeysPart1Item1 (case5BoolAndTrue case5SourceBlock84KeysPart1Item2 (case5BoolAndTrue case5SourceBlock84KeysPart1Item3 rfl))))

private theorem case5SourceBlock84RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry184.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry185.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry188.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry190.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry191.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry192.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart2Item0 : case5RowOk ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart2Item0 : decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey) case5BEntry184 case5BEntryMem184 (by decide))

theorem case5SourceBlock84RowsPart2Item1 : case5RowOk ((84,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry185 case5BEntryMem185
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart2Item1 : decide (((84,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey) case5BEntry185 case5BEntryMem185 (by decide))

theorem case5SourceBlock84RowsPart2Item2 : case5RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart2Item2 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock84RowsPart2Item3 : case5RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart2Item3 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock84RowsPart2 : case5RowsForBlock84Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part2, List.all_cons, List.all_nil, case5SourceBlock84RowsPart2Item0, case5SourceBlock84RowsPart2Item1, case5SourceBlock84RowsPart2Item2, case5SourceBlock84RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart2 :
    case5RowsForBlock84Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,8,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,9,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart2Item0 (case5BoolAndTrue case5SourceBlock84KeysPart2Item1 (case5BoolAndTrue case5SourceBlock84KeysPart2Item2 (case5BoolAndTrue case5SourceBlock84KeysPart2Item3 rfl))))

theorem case5SourceBlock84RowsPart3Item0 : case5RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart3Item0 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock84RowsPart3Item1 : case5RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart3Item1 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock84RowsPart3Item2 : case5RowOk ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart3Item2 : decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock84RowsPart3Item3 : case5RowOk ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart3Item3 : decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock84RowsPart3 : case5RowsForBlock84Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part3, List.all_cons, List.all_nil, case5SourceBlock84RowsPart3Item0, case5SourceBlock84RowsPart3Item1, case5SourceBlock84RowsPart3Item2, case5SourceBlock84RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart3 :
    case5RowsForBlock84Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart3Item0 (case5BoolAndTrue case5SourceBlock84KeysPart3Item1 (case5BoolAndTrue case5SourceBlock84KeysPart3Item2 (case5BoolAndTrue case5SourceBlock84KeysPart3Item3 rfl))))

private theorem case5SourceBlock84RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry193.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry194.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry197.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry199.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry200.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry201.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart4Item0 : case5RowOk ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart4Item0 : decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey) case5BEntry193 case5BEntryMem193 (by decide))

theorem case5SourceBlock84RowsPart4Item1 : case5RowOk ((84,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry194 case5BEntryMem194
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart4Item1 : decide (((84,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey) case5BEntry194 case5BEntryMem194 (by decide))

theorem case5SourceBlock84RowsPart4Item2 : case5RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart4Item2 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock84RowsPart4Item3 : case5RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart4Item3 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock84RowsPart4 : case5RowsForBlock84Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part4, List.all_cons, List.all_nil, case5SourceBlock84RowsPart4Item0, case5SourceBlock84RowsPart4Item1, case5SourceBlock84RowsPart4Item2, case5SourceBlock84RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart4 :
    case5RowsForBlock84Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,6,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,7,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart4Item0 (case5BoolAndTrue case5SourceBlock84KeysPart4Item1 (case5BoolAndTrue case5SourceBlock84KeysPart4Item2 (case5BoolAndTrue case5SourceBlock84KeysPart4Item3 rfl))))

theorem case5SourceBlock84RowsPart5Item0 : case5RowOk ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart5Item0 : decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock84RowsPart5Item1 : case5RowOk ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart5Item1 : decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock84RowsPart5Item2 : case5RowOk ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart5Item2 : decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey) case5BEntry200 case5BEntryMem200 (by decide))

theorem case5SourceBlock84RowsPart5Item3 : case5RowOk ((84,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry201 case5BEntryMem201
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart5Item3 : decide (((84,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey) case5BEntry201 case5BEntryMem201 (by decide))

theorem case5SourceBlock84RowsPart5 : case5RowsForBlock84Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part5, List.all_cons, List.all_nil, case5SourceBlock84RowsPart5Item0, case5SourceBlock84RowsPart5Item1, case5SourceBlock84RowsPart5Item2, case5SourceBlock84RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart5 :
    case5RowsForBlock84Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,4,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,5,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart5Item0 (case5BoolAndTrue case5SourceBlock84KeysPart5Item1 (case5BoolAndTrue case5SourceBlock84KeysPart5Item2 (case5BoolAndTrue case5SourceBlock84KeysPart5Item3 rfl))))

private theorem case5SourceBlock84RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry203.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry204.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry205.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry206.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry208.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry209.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry213.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart6Item0 : case5RowOk ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart6Item0 : decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock84RowsPart6Item1 : case5RowOk ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart6Item1 : decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock84RowsPart6Item2 : case5RowOk ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart6Item2 : decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey) case5BEntry205 case5BEntryMem205 (by decide))

theorem case5SourceBlock84RowsPart6Item3 : case5RowOk ((84,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry206 case5BEntryMem206
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart6Item3 : decide (((84,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey) case5BEntry206 case5BEntryMem206 (by decide))

theorem case5SourceBlock84RowsPart6 : case5RowsForBlock84Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part6, List.all_cons, List.all_nil, case5SourceBlock84RowsPart6Item0, case5SourceBlock84RowsPart6Item1, case5SourceBlock84RowsPart6Item2, case5SourceBlock84RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart6 :
    case5RowsForBlock84Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,2,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,3,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart6Item0 (case5BoolAndTrue case5SourceBlock84KeysPart6Item1 (case5BoolAndTrue case5SourceBlock84KeysPart6Item2 (case5BoolAndTrue case5SourceBlock84KeysPart6Item3 rfl))))

theorem case5SourceBlock84RowsPart7Item0 : case5RowOk ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart7Item0 : decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey) case5BEntry208 case5BEntryMem208 (by decide))

theorem case5SourceBlock84RowsPart7Item1 : case5RowOk ((84,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry209 case5BEntryMem209
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart7Item1 : decide (((84,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey) case5BEntry209 case5BEntryMem209 (by decide))

theorem case5SourceBlock84RowsPart7Item2 : case5RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart7Item2 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock84RowsPart7Item3 : case5RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart7Item3 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock84RowsPart7 : case5RowsForBlock84Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part7, List.all_cons, List.all_nil, case5SourceBlock84RowsPart7Item0, case5SourceBlock84RowsPart7Item1, case5SourceBlock84RowsPart7Item2, case5SourceBlock84RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart7 :
    case5RowsForBlock84Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,1,0,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,1,1,4⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart7Item0 (case5BoolAndTrue case5SourceBlock84KeysPart7Item1 (case5BoolAndTrue case5SourceBlock84KeysPart7Item2 (case5BoolAndTrue case5SourceBlock84KeysPart7Item3 rfl))))

private theorem case5SourceBlock84RowsPart8Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry215.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry216.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry217.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry218.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry220.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry221.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry222.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart8Item0 : case5RowOk ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart8Item0 : decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock84RowsPart8Item1 : case5RowOk ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart8Item1 : decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey) case5BEntry215 case5BEntryMem215 (by decide))

theorem case5SourceBlock84RowsPart8Item2 : case5RowOk ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart8Item2 : decide (((84,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey) case5BEntry216 case5BEntryMem216 (by decide))

theorem case5SourceBlock84RowsPart8Item3 : case5RowOk ((84,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart8Item3 : decide (((84,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey) case5BEntry217 case5BEntryMem217 (by decide))

theorem case5SourceBlock84RowsPart8 : case5RowsForBlock84Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part8, List.all_cons, List.all_nil, case5SourceBlock84RowsPart8Item0, case5SourceBlock84RowsPart8Item1, case5SourceBlock84RowsPart8Item2, case5SourceBlock84RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart8 :
    case5RowsForBlock84Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart8Item0 (case5BoolAndTrue case5SourceBlock84KeysPart8Item1 (case5BoolAndTrue case5SourceBlock84KeysPart8Item2 (case5BoolAndTrue case5SourceBlock84KeysPart8Item3 rfl))))

theorem case5SourceBlock84RowsPart9Item0 : case5RowOk ((84,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry218 case5BEntryMem218
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart9Item0 : decide (((84,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey) case5BEntry218 case5BEntryMem218 (by decide))

theorem case5SourceBlock84RowsPart9Item1 : case5RowOk ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart9Item1 : decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock84RowsPart9Item2 : case5RowOk ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart9Item2 : decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey) case5BEntry221 case5BEntryMem221 (by decide))

theorem case5SourceBlock84RowsPart9Item3 : case5RowOk ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart9Item3 : decide (((84,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey) case5BEntry222 case5BEntryMem222 (by decide))

theorem case5SourceBlock84RowsPart9 : case5RowsForBlock84Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part9, List.all_cons, List.all_nil, case5SourceBlock84RowsPart9Item0, case5SourceBlock84RowsPart9Item1, case5SourceBlock84RowsPart9Item2, case5SourceBlock84RowsPart9Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart9 :
    case5RowsForBlock84Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart9Item0 (case5BoolAndTrue case5SourceBlock84KeysPart9Item1 (case5BoolAndTrue case5SourceBlock84KeysPart9Item2 (case5BoolAndTrue case5SourceBlock84KeysPart9Item3 rfl))))

private theorem case5SourceBlock84RowsPart10Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry223.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry224.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry226.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry227.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry228.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry230.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry232.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry233.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart10Item0 : case5RowOk ((84,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart10Item0 : decide (((84,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey) case5BEntry223 case5BEntryMem223 (by decide))

theorem case5SourceBlock84RowsPart10Item1 : case5RowOk ((84,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry224 case5BEntryMem224
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart10Item1 : decide (((84,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey) case5BEntry224 case5BEntryMem224 (by decide))

theorem case5SourceBlock84RowsPart10Item2 : case5RowOk ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart10Item2 : decide (((84,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey) case5BEntry226 case5BEntryMem226 (by decide))

theorem case5SourceBlock84RowsPart10Item3 : case5RowOk ((84,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart10Item3 : decide (((84,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey) case5BEntry227 case5BEntryMem227 (by decide))

theorem case5SourceBlock84RowsPart10 : case5RowsForBlock84Part10.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part10, List.all_cons, List.all_nil, case5SourceBlock84RowsPart10Item0, case5SourceBlock84RowsPart10Item1, case5SourceBlock84RowsPart10Item2, case5SourceBlock84RowsPart10Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart10 :
    case5RowsForBlock84Part10.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart10Item0 (case5BoolAndTrue case5SourceBlock84KeysPart10Item1 (case5BoolAndTrue case5SourceBlock84KeysPart10Item2 (case5BoolAndTrue case5SourceBlock84KeysPart10Item3 rfl))))

theorem case5SourceBlock84RowsPart11Item0 : case5RowOk ((84,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry228 case5BEntryMem228
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart11Item0 : decide (((84,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey) case5BEntry228 case5BEntryMem228 (by decide))

theorem case5SourceBlock84RowsPart11Item1 : case5RowOk ((84,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry230 case5BEntryMem230
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart11Item1 : decide (((84,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey) case5BEntry230 case5BEntryMem230 (by decide))

theorem case5SourceBlock84RowsPart11Item2 : case5RowOk ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart11Item2 : decide (((84,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey) case5BEntry232 case5BEntryMem232 (by decide))

theorem case5SourceBlock84RowsPart11Item3 : case5RowOk ((84,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart10Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart11Item3 : decide (((84,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey) case5BEntry233 case5BEntryMem233 (by decide))

theorem case5SourceBlock84RowsPart11 : case5RowsForBlock84Part11.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part11, List.all_cons, List.all_nil, case5SourceBlock84RowsPart11Item0, case5SourceBlock84RowsPart11Item1, case5SourceBlock84RowsPart11Item2, case5SourceBlock84RowsPart11Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart11 :
    case5RowsForBlock84Part11.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,2,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,2,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart11Item0 (case5BoolAndTrue case5SourceBlock84KeysPart11Item1 (case5BoolAndTrue case5SourceBlock84KeysPart11Item2 (case5BoolAndTrue case5SourceBlock84KeysPart11Item3 rfl))))

private theorem case5SourceBlock84RowsPart12Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry234.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry235.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry237.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry238.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry241.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry243.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry244.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry245.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart12Item0 : case5RowOk ((84,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart12Item0 : decide (((84,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey) case5BEntry234 case5BEntryMem234 (by decide))

theorem case5SourceBlock84RowsPart12Item1 : case5RowOk ((84,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry235 case5BEntryMem235
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart12Item1 : decide (((84,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey) case5BEntry235 case5BEntryMem235 (by decide))

theorem case5SourceBlock84RowsPart12Item2 : case5RowOk ((84,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart12Item2 : decide (((84,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey) case5BEntry237 case5BEntryMem237 (by decide))

theorem case5SourceBlock84RowsPart12Item3 : case5RowOk ((84,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry238 case5BEntryMem238
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart12Item3 : decide (((84,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey) case5BEntry238 case5BEntryMem238 (by decide))

theorem case5SourceBlock84RowsPart12 : case5RowsForBlock84Part12.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part12, List.all_cons, List.all_nil, case5SourceBlock84RowsPart12Item0, case5SourceBlock84RowsPart12Item1, case5SourceBlock84RowsPart12Item2, case5SourceBlock84RowsPart12Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart12 :
    case5RowsForBlock84Part12.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,3,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,1,3,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart12Item0 (case5BoolAndTrue case5SourceBlock84KeysPart12Item1 (case5BoolAndTrue case5SourceBlock84KeysPart12Item2 (case5BoolAndTrue case5SourceBlock84KeysPart12Item3 rfl))))

theorem case5SourceBlock84RowsPart13Item0 : case5RowOk ((84,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry241 case5BEntryMem241
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart13Item0 : decide (((84,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey) case5BEntry241 case5BEntryMem241 (by decide))

theorem case5SourceBlock84RowsPart13Item1 : case5RowOk ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart13Item1 : decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock84RowsPart13Item2 : case5RowOk ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart13Item2 : decide (((84,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock84RowsPart13Item3 : case5RowOk ((84,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart12Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart13Item3 : decide (((84,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock84RowsPart13 : case5RowsForBlock84Part13.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part13, List.all_cons, List.all_nil, case5SourceBlock84RowsPart13Item0, case5SourceBlock84RowsPart13Item1, case5SourceBlock84RowsPart13Item2, case5SourceBlock84RowsPart13Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart13 :
    case5RowsForBlock84Part13.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,1,4,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart13Item0 (case5BoolAndTrue case5SourceBlock84KeysPart13Item1 (case5BoolAndTrue case5SourceBlock84KeysPart13Item2 (case5BoolAndTrue case5SourceBlock84KeysPart13Item3 rfl))))

private theorem case5SourceBlock84RowsPart14Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry246.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry247.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry250.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry251.2))) && (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry252.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry255.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry265.2)))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart14Item0 : case5RowOk ((84,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).1).1).1)
theorem case5SourceBlock84KeysPart14Item0 : decide (((84,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry246 case5BEntryMem246 (by decide))

theorem case5SourceBlock84RowsPart14Item1 : case5RowOk ((84,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).1).1).2)
theorem case5SourceBlock84KeysPart14Item1 : decide (((84,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry247 case5BEntryMem247 (by decide))

theorem case5SourceBlock84RowsPart14Item2 : case5RowOk ((84,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).1).2).1)
theorem case5SourceBlock84KeysPart14Item2 : decide (((84,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock84RowsPart14Item3 : case5RowOk ((84,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).1).2).2)
theorem case5SourceBlock84KeysPart14Item3 : decide (((84,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry251 case5BEntryMem251 (by decide))

theorem case5SourceBlock84RowsPart14 : case5RowsForBlock84Part14.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part14, List.all_cons, List.all_nil, case5SourceBlock84RowsPart14Item0, case5SourceBlock84RowsPart14Item1, case5SourceBlock84RowsPart14Item2, case5SourceBlock84RowsPart14Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart14 :
    case5RowsForBlock84Part14.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,2,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart14Item0 (case5BoolAndTrue case5SourceBlock84KeysPart14Item1 (case5BoolAndTrue case5SourceBlock84KeysPart14Item2 (case5BoolAndTrue case5SourceBlock84KeysPart14Item3 rfl))))

theorem case5SourceBlock84RowsPart15Item0 : case5RowOk ((84,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).2).1).1)
theorem case5SourceBlock84KeysPart15Item0 : decide (((84,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry252 case5BEntryMem252 (by decide))

theorem case5SourceBlock84RowsPart15Item1 : case5RowOk ((84,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).2).1).2)
theorem case5SourceBlock84KeysPart15Item1 : decide (((84,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry255 case5BEntryMem255 (by decide))

theorem case5SourceBlock84RowsPart15Item2 : case5RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).2).2).1)
theorem case5SourceBlock84KeysPart15Item2 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock84RowsPart15Item3 : case5RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart14Item0_batch).2).2).2)
theorem case5SourceBlock84KeysPart15Item3 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock84RowsPart15 : case5RowsForBlock84Part15.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part15, List.all_cons, List.all_nil, case5SourceBlock84RowsPart15Item0, case5SourceBlock84RowsPart15Item1, case5SourceBlock84RowsPart15Item2, case5SourceBlock84RowsPart15Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart15 :
    case5RowsForBlock84Part15.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,0,2,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,0,2,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart15Item0 (case5BoolAndTrue case5SourceBlock84KeysPart15Item1 (case5BoolAndTrue case5SourceBlock84KeysPart15Item2 (case5BoolAndTrue case5SourceBlock84KeysPart15Item3 rfl))))

private theorem case5SourceBlock84RowsPart16Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry267.2)) && ((sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry269.2) && (sparseRow (case5LookupBlock case5BlockCache 84) case5BEntry270.2))) = true := by decide +kernel

theorem case5SourceBlock84RowsPart16Item0 : case5RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart16Item0_batch).1).1)
theorem case5SourceBlock84KeysPart16Item0 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock84RowsPart16Item1 : case5RowOk ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart16Item0_batch).1).2)
theorem case5SourceBlock84KeysPart16Item1 : decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock84RowsPart16Item2 : case5RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart16Item0_batch).2).1)
theorem case5SourceBlock84KeysPart16Item2 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock84RowsPart16Item3 : case5RowOk ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock84RowsPart16Item0_batch).2).2)
theorem case5SourceBlock84KeysPart16Item3 : decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((84,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock84RowsPart16 : case5RowsForBlock84Part16.all case5RowOk = true := by
  simp only [case5RowsForBlock84Part16, List.all_cons, List.all_nil, case5SourceBlock84RowsPart16Item0, case5SourceBlock84RowsPart16Item1, case5SourceBlock84RowsPart16Item2, case5SourceBlock84RowsPart16Item3, Bool.true_and]

theorem case5SourceBlock84KeysPart16 :
    case5RowsForBlock84Part16.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((84,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock84KeysPart16Item0 (case5BoolAndTrue case5SourceBlock84KeysPart16Item1 (case5BoolAndTrue case5SourceBlock84KeysPart16Item2 (case5BoolAndTrue case5SourceBlock84KeysPart16Item3 rfl))))

theorem case5SourceBlock84Rows :
    case5RangeCheck case5ActualBlockRowsOK 84 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock84.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock84RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock84RowsPart0 p hp

theorem case5SourceBlock84Keys :
    case5RangeCheck case5ActualBlockKeysOK 84 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock84.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock84 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart16 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart16 p hPart16
  rcases or_comm.mp (List.mem_append.mp hp) with hPart15 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart15 p hPart15
  rcases or_comm.mp (List.mem_append.mp hp) with hPart14 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart14 p hPart14
  rcases or_comm.mp (List.mem_append.mp hp) with hPart13 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart13 p hPart13
  rcases or_comm.mp (List.mem_append.mp hp) with hPart12 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart12 p hPart12
  rcases or_comm.mp (List.mem_append.mp hp) with hPart11 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart11 p hPart11
  rcases or_comm.mp (List.mem_append.mp hp) with hPart10 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart10 p hPart10
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock84KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock84KeysPart0 p hp


theorem case5SourceBlock85Enum :
    case5RangeCheck case5RowBlockCheck 85 1 = true :=
  case5BoundedRows_check 85 (by decide +kernel)

private theorem case5SourceBlock85RowsPart0Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry176.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry177.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry178.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry179.2))) && (((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry180.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry181.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry182.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry183.2)))) = true := by decide +kernel

theorem case5SourceBlock85RowsPart0Item0 : case5RowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).1).1).1)
theorem case5SourceBlock85KeysPart0Item0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry176 case5BEntryMem176 (by decide))

theorem case5SourceBlock85RowsPart0Item1 : case5RowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).1).1).2)
theorem case5SourceBlock85KeysPart0Item1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry177 case5BEntryMem177 (by decide))

theorem case5SourceBlock85RowsPart0Item2 : case5RowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).1).2).1)
theorem case5SourceBlock85KeysPart0Item2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry178 case5BEntryMem178 (by decide))

theorem case5SourceBlock85RowsPart0Item3 : case5RowOk ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).1).2).2)
theorem case5SourceBlock85KeysPart0Item3 : decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry179 case5BEntryMem179 (by decide))

theorem case5SourceBlock85RowsPart0 : case5RowsForBlock85Part0.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part0, List.all_cons, List.all_nil, case5SourceBlock85RowsPart0Item0, case5SourceBlock85RowsPart0Item1, case5SourceBlock85RowsPart0Item2, case5SourceBlock85RowsPart0Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart0 :
    case5RowsForBlock85Part0.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart0Item0 (case5BoolAndTrue case5SourceBlock85KeysPart0Item1 (case5BoolAndTrue case5SourceBlock85KeysPart0Item2 (case5BoolAndTrue case5SourceBlock85KeysPart0Item3 rfl))))

theorem case5SourceBlock85RowsPart1Item0 : case5RowOk ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).2).1).1)
theorem case5SourceBlock85KeysPart1Item0 : decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry180 case5BEntryMem180 (by decide))

theorem case5SourceBlock85RowsPart1Item1 : case5RowOk ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).2).1).2)
theorem case5SourceBlock85KeysPart1Item1 : decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey) case5BEntry181 case5BEntryMem181 (by decide))

theorem case5SourceBlock85RowsPart1Item2 : case5RowOk ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).2).2).1)
theorem case5SourceBlock85KeysPart1Item2 : decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey) case5BEntry182 case5BEntryMem182 (by decide))

theorem case5SourceBlock85RowsPart1Item3 : case5RowOk ((85,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart0Item0_batch).2).2).2)
theorem case5SourceBlock85KeysPart1Item3 : decide (((85,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey) case5BEntry183 case5BEntryMem183 (by decide))

theorem case5SourceBlock85RowsPart1 : case5RowsForBlock85Part1.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part1, List.all_cons, List.all_nil, case5SourceBlock85RowsPart1Item0, case5SourceBlock85RowsPart1Item1, case5SourceBlock85RowsPart1Item2, case5SourceBlock85RowsPart1Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart1 :
    case5RowsForBlock85Part1.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,5,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,6,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,7,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart1Item0 (case5BoolAndTrue case5SourceBlock85KeysPart1Item1 (case5BoolAndTrue case5SourceBlock85KeysPart1Item2 (case5BoolAndTrue case5SourceBlock85KeysPart1Item3 rfl))))

private theorem case5SourceBlock85RowsPart2Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry187.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry188.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry189.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry190.2))) && (((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry191.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry192.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry196.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry197.2)))) = true := by decide +kernel

theorem case5SourceBlock85RowsPart2Item0 : case5RowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).1).1).1)
theorem case5SourceBlock85KeysPart2Item0 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry187 case5BEntryMem187 (by decide))

theorem case5SourceBlock85RowsPart2Item1 : case5RowOk ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).1).1).2)
theorem case5SourceBlock85KeysPart2Item1 : decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry188 case5BEntryMem188 (by decide))

theorem case5SourceBlock85RowsPart2Item2 : case5RowOk ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).1).2).1)
theorem case5SourceBlock85KeysPart2Item2 : decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry189 case5BEntryMem189 (by decide))

theorem case5SourceBlock85RowsPart2Item3 : case5RowOk ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).1).2).2)
theorem case5SourceBlock85KeysPart2Item3 : decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey) case5BEntry190 case5BEntryMem190 (by decide))

theorem case5SourceBlock85RowsPart2 : case5RowsForBlock85Part2.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part2, List.all_cons, List.all_nil, case5SourceBlock85RowsPart2Item0, case5SourceBlock85RowsPart2Item1, case5SourceBlock85RowsPart2Item2, case5SourceBlock85RowsPart2Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart2 :
    case5RowsForBlock85Part2.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart2Item0 (case5BoolAndTrue case5SourceBlock85KeysPart2Item1 (case5BoolAndTrue case5SourceBlock85KeysPart2Item2 (case5BoolAndTrue case5SourceBlock85KeysPart2Item3 rfl))))

theorem case5SourceBlock85RowsPart3Item0 : case5RowOk ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).2).1).1)
theorem case5SourceBlock85KeysPart3Item0 : decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey) case5BEntry191 case5BEntryMem191 (by decide))

theorem case5SourceBlock85RowsPart3Item1 : case5RowOk ((85,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).2).1).2)
theorem case5SourceBlock85KeysPart3Item1 : decide (((85,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey) case5BEntry192 case5BEntryMem192 (by decide))

theorem case5SourceBlock85RowsPart3Item2 : case5RowOk ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).2).2).1)
theorem case5SourceBlock85KeysPart3Item2 : decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry196 case5BEntryMem196 (by decide))

theorem case5SourceBlock85RowsPart3Item3 : case5RowOk ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart2Item0_batch).2).2).2)
theorem case5SourceBlock85KeysPart3Item3 : decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey) case5BEntry197 case5BEntryMem197 (by decide))

theorem case5SourceBlock85RowsPart3 : case5RowsForBlock85Part3.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part3, List.all_cons, List.all_nil, case5SourceBlock85RowsPart3Item0, case5SourceBlock85RowsPart3Item1, case5SourceBlock85RowsPart3Item2, case5SourceBlock85RowsPart3Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart3 :
    case5RowsForBlock85Part3.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,4,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,5,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart3Item0 (case5BoolAndTrue case5SourceBlock85KeysPart3Item1 (case5BoolAndTrue case5SourceBlock85KeysPart3Item2 (case5BoolAndTrue case5SourceBlock85KeysPart3Item3 rfl))))

private theorem case5SourceBlock85RowsPart4Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry198.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry199.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry203.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry204.2))) && (((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry212.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry213.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry214.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry220.2)))) = true := by decide +kernel

theorem case5SourceBlock85RowsPart4Item0 : case5RowOk ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).1).1).1)
theorem case5SourceBlock85KeysPart4Item0 : decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey) case5BEntry198 case5BEntryMem198 (by decide))

theorem case5SourceBlock85RowsPart4Item1 : case5RowOk ((85,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).1).1).2)
theorem case5SourceBlock85KeysPart4Item1 : decide (((85,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey) case5BEntry199 case5BEntryMem199 (by decide))

theorem case5SourceBlock85RowsPart4Item2 : case5RowOk ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).1).2).1)
theorem case5SourceBlock85KeysPart4Item2 : decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey) case5BEntry203 case5BEntryMem203 (by decide))

theorem case5SourceBlock85RowsPart4Item3 : case5RowOk ((85,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).1).2).2)
theorem case5SourceBlock85KeysPart4Item3 : decide (((85,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey) case5BEntry204 case5BEntryMem204 (by decide))

theorem case5SourceBlock85RowsPart4 : case5RowsForBlock85Part4.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part4, List.all_cons, List.all_nil, case5SourceBlock85RowsPart4Item0, case5SourceBlock85RowsPart4Item1, case5SourceBlock85RowsPart4Item2, case5SourceBlock85RowsPart4Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart4 :
    case5RowsForBlock85Part4.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,1,2,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,3,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,0,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,1,1,3⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart4Item0 (case5BoolAndTrue case5SourceBlock85KeysPart4Item1 (case5BoolAndTrue case5SourceBlock85KeysPart4Item2 (case5BoolAndTrue case5SourceBlock85KeysPart4Item3 rfl))))

theorem case5SourceBlock85RowsPart5Item0 : case5RowOk ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).2).1).1)
theorem case5SourceBlock85KeysPart5Item0 : decide (((85,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey) case5BEntry212 case5BEntryMem212 (by decide))

theorem case5SourceBlock85RowsPart5Item1 : case5RowOk ((85,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).2).1).2)
theorem case5SourceBlock85KeysPart5Item1 : decide (((85,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey) case5BEntry213 case5BEntryMem213 (by decide))

theorem case5SourceBlock85RowsPart5Item2 : case5RowOk ((85,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).2).2).1)
theorem case5SourceBlock85KeysPart5Item2 : decide (((85,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey) case5BEntry214 case5BEntryMem214 (by decide))

theorem case5SourceBlock85RowsPart5Item3 : case5RowOk ((85,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart4Item0_batch).2).2).2)
theorem case5SourceBlock85KeysPart5Item3 : decide (((85,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey) case5BEntry220 case5BEntryMem220 (by decide))

theorem case5SourceBlock85RowsPart5 : case5RowsForBlock85Part5.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part5, List.all_cons, List.all_nil, case5SourceBlock85RowsPart5Item0, case5SourceBlock85RowsPart5Item1, case5SourceBlock85RowsPart5Item2, case5SourceBlock85RowsPart5Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart5 :
    case5RowsForBlock85Part5.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,1,2,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,2,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,2,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,1,2,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart5Item0 (case5BoolAndTrue case5SourceBlock85KeysPart5Item1 (case5BoolAndTrue case5SourceBlock85KeysPart5Item2 (case5BoolAndTrue case5SourceBlock85KeysPart5Item3 rfl))))

private theorem case5SourceBlock85RowsPart6Item0_batch :
    ((((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry243.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry244.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry245.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry250.2))) && (((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry264.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry265.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry266.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry267.2)))) = true := by decide +kernel

theorem case5SourceBlock85RowsPart6Item0 : case5RowOk ((85,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).1).1).1)
theorem case5SourceBlock85KeysPart6Item0 : decide (((85,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry243 case5BEntryMem243 (by decide))

theorem case5SourceBlock85RowsPart6Item1 : case5RowOk ((85,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).1).1).2)
theorem case5SourceBlock85KeysPart6Item1 : decide (((85,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry244 case5BEntryMem244 (by decide))

theorem case5SourceBlock85RowsPart6Item2 : case5RowOk ((85,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).1).2).1)
theorem case5SourceBlock85KeysPart6Item2 : decide (((85,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry245 case5BEntryMem245 (by decide))

theorem case5SourceBlock85RowsPart6Item3 : case5RowOk ((85,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).1).2).2)
theorem case5SourceBlock85KeysPart6Item3 : decide (((85,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry250 case5BEntryMem250 (by decide))

theorem case5SourceBlock85RowsPart6 : case5RowsForBlock85Part6.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part6, List.all_cons, List.all_nil, case5SourceBlock85RowsPart6Item0, case5SourceBlock85RowsPart6Item1, case5SourceBlock85RowsPart6Item2, case5SourceBlock85RowsPart6Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart6 :
    case5RowsForBlock85Part6.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,0,2,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,2,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,2,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,0,2,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart6Item0 (case5BoolAndTrue case5SourceBlock85KeysPart6Item1 (case5BoolAndTrue case5SourceBlock85KeysPart6Item2 (case5BoolAndTrue case5SourceBlock85KeysPart6Item3 rfl))))

theorem case5SourceBlock85RowsPart7Item0 : case5RowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).2).1).1)
theorem case5SourceBlock85KeysPart7Item0 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey) case5BEntry264 case5BEntryMem264 (by decide))

theorem case5SourceBlock85RowsPart7Item1 : case5RowOk ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).2).1).2)
theorem case5SourceBlock85KeysPart7Item1 : decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey) case5BEntry265 case5BEntryMem265 (by decide))

theorem case5SourceBlock85RowsPart7Item2 : case5RowOk ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).2).2).1)
theorem case5SourceBlock85KeysPart7Item2 : decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey) case5BEntry266 case5BEntryMem266 (by decide))

theorem case5SourceBlock85RowsPart7Item3 : case5RowOk ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart6Item0_batch).2).2).2)
theorem case5SourceBlock85KeysPart7Item3 : decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey) case5BEntry267 case5BEntryMem267 (by decide))

theorem case5SourceBlock85RowsPart7 : case5RowsForBlock85Part7.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part7, List.all_cons, List.all_nil, case5SourceBlock85RowsPart7Item0, case5SourceBlock85RowsPart7Item1, case5SourceBlock85RowsPart7Item2, case5SourceBlock85RowsPart7Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart7 :
    case5RowsForBlock85Part7.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,2,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,3,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart7Item0 (case5BoolAndTrue case5SourceBlock85KeysPart7Item1 (case5BoolAndTrue case5SourceBlock85KeysPart7Item2 (case5BoolAndTrue case5SourceBlock85KeysPart7Item3 rfl))))

private theorem case5SourceBlock85RowsPart8Item0_batch :
    (((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry268.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry269.2)) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry270.2) && ((sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry271.2) && (sparseRow (case5LookupBlock case5BlockCache 85) case5BEntry272.2)))) = true := by decide +kernel

theorem case5SourceBlock85RowsPart8Item0 : case5RowOk ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart8Item0_batch).1).1)
theorem case5SourceBlock85KeysPart8Item0 : decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey) case5BEntry268 case5BEntryMem268 (by decide))

theorem case5SourceBlock85RowsPart8Item1 : case5RowOk ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart8Item0_batch).1).2)
theorem case5SourceBlock85KeysPart8Item1 : decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey) case5BEntry269 case5BEntryMem269 (by decide))

theorem case5SourceBlock85RowsPart8Item2 : case5RowOk ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart8Item0_batch).2).1)
theorem case5SourceBlock85KeysPart8Item2 : decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey) case5BEntry270 case5BEntryMem270 (by decide))

theorem case5SourceBlock85RowsPart8Item3 : case5RowOk ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart8Item0_batch).2).2).1)
theorem case5SourceBlock85KeysPart8Item3 : decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey) case5BEntry271 case5BEntryMem271 (by decide))

theorem case5SourceBlock85RowsPart8 : case5RowsForBlock85Part8.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part8, List.all_cons, List.all_nil, case5SourceBlock85RowsPart8Item0, case5SourceBlock85RowsPart8Item1, case5SourceBlock85RowsPart8Item2, case5SourceBlock85RowsPart8Item3, Bool.true_and]

theorem case5SourceBlock85KeysPart8 :
    case5RowsForBlock85Part8.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,4,0⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,0,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,1,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && (decide (((85,⟨3,1,1,1,2,1⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true)))) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart8Item0 (case5BoolAndTrue case5SourceBlock85KeysPart8Item1 (case5BoolAndTrue case5SourceBlock85KeysPart8Item2 (case5BoolAndTrue case5SourceBlock85KeysPart8Item3 rfl))))

theorem case5SourceBlock85RowsPart9Item0 : case5RowOk ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) = true :=
  case5RowOK_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272
    (by decide) (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case5SourceBlock85RowsPart8Item0_batch).2).2).2)
theorem case5SourceBlock85KeysPart9Item0 : decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) = true :=
  decide_eq_true (case5RowKeyMem_of_entry ((85,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey) case5BEntry272 case5BEntryMem272 (by decide))

theorem case5SourceBlock85RowsPart9 : case5RowsForBlock85Part9.all case5RowOk = true := by
  simp only [case5RowsForBlock85Part9, List.all_cons, List.all_nil, case5SourceBlock85RowsPart9Item0, Bool.true_and]

theorem case5SourceBlock85KeysPart9 :
    case5RowsForBlock85Part9.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true := by
  change (decide (((85,⟨3,1,1,1,0,2⟩) : ℕ × Case5RowKey).2 ∈ case5BTable.map Prod.fst) && true) = true
  exact (case5BoolAndTrue case5SourceBlock85KeysPart9Item0 rfl)

theorem case5SourceBlock85Rows :
    case5RangeCheck case5ActualBlockRowsOK 85 1 = true := by
  apply case5RangeCheck_one
  change (case5RowsForBlock85.all case5RowOk) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock85RowsPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock85RowsPart0 p hp

theorem case5SourceBlock85Keys :
    case5RangeCheck case5ActualBlockKeysOK 85 1 = true := by
  apply case5RangeCheck_one
  change case5RowsForBlock85.all (fun p => decide (p.2 ∈ case5BTable.map Prod.fst)) = true
  apply List.all_eq_true.mpr
  intro p hp
  unfold case5RowsForBlock85 at hp
  rcases or_comm.mp (List.mem_append.mp hp) with hPart9 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart9 p hPart9
  rcases or_comm.mp (List.mem_append.mp hp) with hPart8 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart8 p hPart8
  rcases or_comm.mp (List.mem_append.mp hp) with hPart7 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart7 p hPart7
  rcases or_comm.mp (List.mem_append.mp hp) with hPart6 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart6 p hPart6
  rcases or_comm.mp (List.mem_append.mp hp) with hPart5 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart5 p hPart5
  rcases or_comm.mp (List.mem_append.mp hp) with hPart4 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart4 p hPart4
  rcases or_comm.mp (List.mem_append.mp hp) with hPart3 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart3 p hPart3
  rcases or_comm.mp (List.mem_append.mp hp) with hPart2 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart2 p hPart2
  rcases or_comm.mp (List.mem_append.mp hp) with hPart1 | hp
  · exact List.all_eq_true.mp case5SourceBlock85KeysPart1 p hPart1
  exact List.all_eq_true.mp case5SourceBlock85KeysPart0 p hp

end Conjectures.Erdos.P931.FourThree
